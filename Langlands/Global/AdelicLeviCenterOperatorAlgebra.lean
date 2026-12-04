import Langlands.Global.AdelicNormOneEnvelopingAdjoint
import Langlands.Algebra.EnvelopingCharacterShift

/-! # Character shifts and Hermitian adjoints of adelic centre operators -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme InfiniteAdelicGroupPoints Automorphic.GroupSchemeFunctions
  Langlands.Geometry.Manifold Algebra.EnvelopingCharacterShift

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)

local notation "Z" => AdelicEnvelopingCenter F G hs
local notation "U" => AdelicEnvelopingAlgebra F G hs
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "IG" => 𝓘(ℝ, smoothModel F d)
local notation "adj" => adelicCenterAdjoint hs

/-- Character shifts by opposite linear forms cancel on the centre. -/
theorem centerShift_apply_neg_shift {L₀ : Type*} [LieRing L₀] [LieAlgebra ℂ L₀]
    (χ : L₀ →ₗ[ℂ] ℂ) (hχ : ∀ X Y, χ ⁅X, Y⁆ = 0)
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L₀)) :
    centerShift χ hχ (centerShift (-χ) (neg_lie_eq_zero χ hχ) z) = z := by
  apply Subtype.ext
  change shift χ hχ (shift (-χ) (neg_lie_eq_zero χ hχ) z.val) = z.val
  rw [← AlgHom.comp_apply, shift_comp_neg, AlgHom.id_apply]

/-- The centre adjoint reverses products. -/
theorem adelicCenterAdjoint_mul (z w : Z) : adj (z * w) = adj w * adj z := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let : LieGroup IG (minSmoothness ℝ 3) G∞ := LieGroup.of_le (n := ∞) (by simp)
  apply Subtype.ext
  exact Algebra.complexifiedEnvelopingAdjoint_mul (GroupLieAlgebra IG G∞) z.val w.val

/-- Applying the centre adjoint twice returns the original operator. -/
theorem adelicCenterAdjoint_involutive : Function.Involutive adj := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let : LieGroup IG (minSmoothness ℝ 3) G∞ := LieGroup.of_le (n := ∞) (by simp)
  intro z
  apply Subtype.ext
  exact Algebra.complexifiedEnvelopingAdjoint_involutive (GroupLieAlgebra IG G∞) z.val

/-- The adjoint of the monic expression is monic in the conjugated parameter. -/
def AdelicCenterAdjointMonicStatement : Prop :=
  ∀ {n : ℕ} (z : Fin n → Z) (κ : ℂ),
    adj (κ ^ n • (1 : Z) + ∑ j : Fin n, κ ^ j.val • z j) =
      (starRingEnd ℂ κ) ^ n • (1 : Z) +
        ∑ j : Fin n, (starRingEnd ℂ κ) ^ j.val • adj (z j)

theorem adelicCenterAdjoint_monic : AdelicCenterAdjointMonicStatement hs := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let : LieGroup IG (minSmoothness ℝ 3) G∞ := LieGroup.of_le (n := ∞) (by simp)
  intro n z κ
  have hInj : Function.Injective (Subalgebra.val Z) := Subtype.val_injective
  apply hInj
  have hOne : adelicEnvelopingAdjoint hs (1 : U) = 1 :=
    Algebra.complexifiedEnvelopingAdjoint_one (GroupLieAlgebra IG G∞)
  have hVal (x : Z) : (Subalgebra.val Z) (adj x) =
      adelicEnvelopingAdjoint hs ((Subalgebra.val Z) x) := rfl
  simp only [hVal, map_add, map_sum, map_smul, map_smulₛₗ, map_one, map_pow, hOne]

end Langlands.Global
