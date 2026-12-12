import Mathlib

namespace BootstrapProduct

def neighbors : Fin 5 → Finset (Fin 5) :=
  ![{2, 3, 4}, {2, 3, 4}, {0, 1, 3}, {0, 1, 2}, {0, 1}]

def graph : SimpleGraph (Fin 5) where
  Adj v w := w ∈ neighbors v
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel graph.Adj :=
  fun v w => inferInstanceAs (Decidable (w ∈ neighbors v))

def tensor {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) :
    SimpleGraph (Fin n × Fin m) where
  Adj x y := G.Adj x.1 y.1 ∧ H.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

instance {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (tensor G H).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x.1 y.1 ∧ H.Adj x.2 y.2))

def bootStep {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (infected : Finset V) :
    Finset V :=
  infected ∪ Finset.univ.filter (fun v => r ≤ (infected.filter (fun w => G.Adj v w)).card)

noncomputable def stepSpec {V : Type} [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    Finset V → Finset V := by
  classical
  exact bootStep G r

noncomputable def minNumber {V : Type} [Fintype V] (G : SimpleGraph V) (r : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ seeds : Finset V, seeds.Nonempty ∧ seeds.card = k ∧
    ∃ t : ℕ, ((stepSpec G r)^[t]) seeds = Finset.univ}

theorem stepSpec_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    stepSpec G r = bootStep G r := by
  unfold stepSpec
  congr <;> exact Subsingleton.elim _ _

theorem neighbors_small : ∀ v, (Finset.univ.filter (fun w => graph.Adj v w)).card ≤ 3 := by decide

theorem no_growth (seeds : Finset (Fin 5)) : bootStep graph 4 seeds = seeds := by
  ext v
  rw [bootStep, Finset.mem_union, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, or_iff_left_iff_imp]
  intro h
  have hsub : seeds.filter (fun w => graph.Adj v w) ⊆
      Finset.univ.filter (fun w => graph.Adj v w) := by
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
  have hh := (Finset.card_le_card hsub).trans (neighbors_small v)
  omega

def fourSeeds : Finset (Fin 5 × Fin 5) := {(0, 0), (0, 1), (0, 2), (1, 0)}

theorem four_seeds_card : fourSeeds.card = 4 := by decide

private def infected1 : Finset (Fin 5 × Fin 5) :=
  {(0, 0), (0, 1), (0, 2), (1, 0), (2, 3), (3, 3), (4, 3)}

private theorem infection1 : bootStep (tensor graph graph) 4 fourSeeds = infected1 := by
  decide +kernel

private def infected2 : Finset (Fin 5 × Fin 5) :=
  {(0, 0), (0, 1), (0, 2), (1, 0), (2, 3), (3, 3), (4, 3), (2, 2), (3, 2)}

private theorem infection2 : bootStep (tensor graph graph) 4 infected1 = infected2 := by
  decide +kernel

private def infected3 : Finset (Fin 5 × Fin 5) :=
  {(0, 0), (0, 1), (0, 2), (1, 0), (2, 3), (3, 3), (4, 3), (2, 2), (3, 2), (1, 1)}

private theorem infection3 : bootStep (tensor graph graph) 4 infected2 = infected3 := by
  decide +kernel

private def infected4 : Finset (Fin 5 × Fin 5) :=
  {(0, 0), (0, 1), (0, 2), (1, 0), (2, 3), (3, 3), (4, 3), (2, 2), (3, 2), (1, 1), (2, 4), (3, 4), (4, 2), (4, 4)}

private theorem infection4 : bootStep (tensor graph graph) 4 infected3 = infected4 := by
  decide +kernel

private def infected5 : Finset (Fin 5 × Fin 5) :=
  {(0, 0), (0, 1), (0, 2), (1, 0), (2, 3), (3, 3), (4, 3), (2, 2), (3, 2), (1, 1), (2, 4), (3, 4), (4, 2), (4, 4), (2, 0), (2, 1), (3, 0), (3, 1)}

private theorem infection5 : bootStep (tensor graph graph) 4 infected4 = infected5 := by
  decide +kernel

private def infected6 : Finset (Fin 5 × Fin 5) :=
  {(0, 0), (0, 1), (0, 2), (1, 0), (2, 3), (3, 3), (4, 3), (2, 2), (3, 2), (1, 1), (2, 4), (3, 4), (4, 2), (4, 4), (2, 0), (2, 1), (3, 0), (3, 1), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)}

private theorem infection6 : bootStep (tensor graph graph) 4 infected5 = infected6 := by
  decide +kernel

private def infected7 : Finset (Fin 5 × Fin 5) :=
  Finset.univ

private theorem infection7 : bootStep (tensor graph graph) 4 infected6 = infected7 := by
  decide +kernel
theorem four_seeds_percolate :
    ((bootStep (tensor graph graph) 4)^[7]) fourSeeds = Finset.univ := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq,
    infection1, infection2, infection3, infection4, infection5, infection6, infection7, infected7]

theorem factor_lower : 5 ≤ minNumber graph 4 := by
  have h : stepSpec graph 4 = id := (stepSpec_eq graph 4).trans (funext no_growth)
  have hx : (minNumber graph 4) ∈ {k : ℕ | ∃ seeds : Finset (Fin 5), seeds.Nonempty ∧
      seeds.card = k ∧ ∃ t : ℕ, ((stepSpec graph 4)^[t]) seeds = Finset.univ} := by
    apply Nat.sInf_mem
    exact ⟨5, Finset.univ, by decide, by decide, 0, rfl⟩
  obtain ⟨seeds, _hne, hcard, t, ht⟩ := hx
  rw [h, Function.iterate_id] at ht
  change seeds = Finset.univ at ht
  rw [ht, Finset.card_univ, Fintype.card_fin] at hcard
  omega

theorem product_upper : minNumber (tensor graph graph) 4 ≤ 4 := by
  apply Nat.sInf_le
  refine ⟨fourSeeds, Finset.card_pos.mp (by rw [four_seeds_card]; decide),
    four_seeds_card, 7, ?_⟩
  rw [stepSpec_eq]
  exact four_seeds_percolate

end BootstrapProduct
