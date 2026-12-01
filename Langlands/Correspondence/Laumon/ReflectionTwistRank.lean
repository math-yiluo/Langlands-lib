import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FourierRankComparisons
import Langlands.Correspondence.Laumon.CohomologySheafTensorFlat
import Langlands.Correspondence.Laumon.GenericRankUpperStarIso

/-!
# Ranks of the reflected Tate twist

Proof of `ReflectionTwistRankStatement`: for a complex `K` on the affine line `A` over a finite
field, `T(K) = (-1)^*K ⊗ ℚ̄_ℓ(-1)` has the generic rank of `K`, and its stalk rank at a closed point
`x` is the stalk rank of `K` at `-x` (Laumon (2.3.1.1), pp. 158–159).
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- **The reflection–Tate-twist rank invariance**: `T = (x ↦ -x)^*K ⊗ ℚ̄_ℓ(-1)` on the affine
line has the generic rank of `K`, and its stalk rank at a closed point `x` is that of `K` at the
reflected point `-x`. -/
theorem reflectionTwistRank : ReflectionTwistRankStatement.{u} := by
  intro k _ _ ℓ _ _ K
  dsimp only
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  have : IsIso (fourierNegation k).left := inferInstanceAs (IsIso (affineLine.neg k))
  refine ⟨?_, fun x y hxy ↦ ?_⟩
  · rw [genericRank_tensor_tateTwist, genericRank_upperStar_of_isIso]
  · rw [stalkRank_tensor_tateTwist]
    exact finsum_congr fun i ↦ by
      rw [stalkDimension_upperStar ℓ (fourierNegation k) K i x y hxy.symm]

end Langlands.Henniart.Laumon
