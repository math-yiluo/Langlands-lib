import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceTwistCechExact
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceTwistCechTopDegree
import StacksFrontier.AlgebraicGeometry.Constructions.ProjTwistTensorPow

/-! # Proof of the local Čech exactness of `𝒪(d)ᵃⁿ` on `ℙⁿ_Y` -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Stacks.Ample Stacks.AmpleProjectiveImmersion

namespace Langlands.Cohomology.ArtinComparison

open TwistFrames

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The Čech complexes of `𝒪(d)ᵃⁿ`, `d ≥ 0`, for the cover of `ℙⁿ_Y(ℂ)` by the complex points of
the standard opens are exact in positive degrees locally over `Y(ℂ)`. -/
theorem projectiveSpaceTwistCechExact : ProjectiveSpaceTwistCechExactStatement := by
  intro Y _ _ _ n q d hd
  obtain ⟨D, rfl⟩ : ∃ D : ℕ, d = D := ⟨d.toNat, (Int.toNat_of_nonneg hd).symm⟩
  let e : tensorPowModule (projectiveSpaceOver n Y.left) (projectiveSpaceTwistingSheaf n Y.left)
      (D : ℤ) ≅ twistX n D Y :=
    Stacks.AlgebraicGeometry.ProjTwistTensorPow.tensorPowModuleProjectiveTwistIso n Y.left D ≪≫
      (Scheme.Modules.pullback (toIntegral Y)).mapIso (eqToIso (by
        unfold integralTwist twistIndex
        rw [Nat.cast_one, mul_one]))
  exact isLocallyCechExact_of_iso ((complexModuleAnalytification (complexProjectiveSpace n Y) ⋙
      SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).mapIso e).symm _ _ q
    (isLocallyCechExact_twistAn (Y := Y) n D q)

end Langlands.Cohomology.ArtinComparison
