import Langlands.Shimura.Unitary.HarrisUnitaryConstituentIrreducible
import Langlands.Shimura.Unitary.HarrisUnitaryConstituentDensityProof

/-! # Harish-Chandra's theorem for the summands of `L²(Δ \ G¹)`

The compact-finite smooth constituent of a nonzero, topologically irreducible, closed invariant
subspace of a square-integrable realization of `Δ \ G¹` is an irreducible admissible
`(𝔤, K)`-module (`harrisUnitaryHarishChandra`). Admissibility and irreducibility from density are
proved in `HarrisUnitaryConstituentAdmissible` and `HarrisUnitaryConstituentIrreducible`, and the
density in `HarrisUnitaryConstituentDensityProof`. See `HarrisUnitaryHarishChandraProof.md`. -/

set_option autoImplicit false

namespace Langlands.Shimura

/-- **Harish-Chandra's irreducibility and admissibility** for the summands of `L²(Δ \ G¹)`
(Wallach, *Real reductive groups I*, Theorem 3.4.10 and §3.4.11): the compact-finite smooth
constituent of a nonzero topologically irreducible closed invariant subspace is an irreducible
admissible `(𝔤, K)`-module. -/
theorem harrisUnitaryHarishChandra (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] (d : I) :
    HarrisUnitaryHarishChandraStatement n I d :=
  harrisUnitaryHarishChandra_of_dense n I d (harrisUnitaryConstituentDense n I d)

end Langlands.Shimura
