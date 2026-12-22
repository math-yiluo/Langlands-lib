import Langlands.Stabilization.Elliptic.FirstObstruction
import Langlands.Stabilization.Elliptic.FirstObstructionVanishing
import Langlands.Stabilization.Elliptic.FirstObstructionMeets

/-! # The first obstruction for a regular elliptic element -/

set_option autoImplicit false

namespace Langlands.Stabilization.Elliptic

/-- For a regular elliptic datum and an adelic point in the geometric class of `ψ(γ₀)`, the
first obstruction class exists and is unique, and it is trivial exactly when the point is
conjugate by the adelic points of the derived group to a rational point
(Kottwitz 1986, §§6.2–6.3). -/
theorem firstObstruction : FirstObstructionStatement := by
  intro F _ _ G r hr γA hγ
  exact ⟨r.existsUnique_hasFirstClass hr γA hγ,
    ⟨r.meetsByDerived_of_hasFirstClass_one hr γA, r.hasFirstClass_one_of_meetsByDerived hr γA hγ⟩⟩

end Langlands.Stabilization.Elliptic
