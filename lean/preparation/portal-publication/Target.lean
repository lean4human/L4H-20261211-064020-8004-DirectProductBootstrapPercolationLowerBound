import Mathlib

def wishpool_target_prop : Prop := by
  classical
  let percolationNumber {V : Type} [Fintype V] (G : SimpleGraph V) (r : ℕ) : ℕ :=
    let step : Finset V → Finset V := fun infected =>
      infected ∪ Finset.univ.filter
        (fun v => r ≤ (infected.filter (fun w => G.Adj v w)).card)
    sInf {k : ℕ | ∃ seeds : Finset V, seeds.Nonempty ∧ seeds.card = k ∧
      ∃ t : ℕ, (step^[t]) seeds = Finset.univ}
  exact (∀ (n m r : ℕ), 0 < n → 0 < m → 2 ≤ r →
    ∀ (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
      let directProduct : SimpleGraph (Fin n × Fin m) :=
        { Adj := fun x y => G.Adj x.1 y.1 ∧ H.Adj x.2 y.2
          symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
          loopless := ⟨fun _ h => G.irrefl h.1⟩ }
      min (percolationNumber G r) (percolationNumber H r) ≤
        percolationNumber directProduct r)
