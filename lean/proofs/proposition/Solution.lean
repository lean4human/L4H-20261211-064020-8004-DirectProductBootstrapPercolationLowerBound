import Target
import BootstrapProductCounterexample

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hh := h 5 5 4 (by decide) (by decide) (by decide)
    BootstrapProduct.graph BootstrapProduct.graph
  change min (BootstrapProduct.minNumber BootstrapProduct.graph 4)
      (BootstrapProduct.minNumber BootstrapProduct.graph 4) ≤
    BootstrapProduct.minNumber (BootstrapProduct.tensor BootstrapProduct.graph BootstrapProduct.graph) 4 at hh
  rw [min_self] at hh
  exact (by decide : ¬ 5 ≤ 4)
    (BootstrapProduct.factor_lower.trans (hh.trans BootstrapProduct.product_upper))
