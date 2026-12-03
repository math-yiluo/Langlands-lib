import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicFourier
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicOrbitChange
import Langlands.HarmonicAnalysis.UnitConjugation.SliceDiscriminantFactor
import Langlands.HarmonicAnalysis.UnitConjugation.TraceFormPairing

/-! # The discriminant in idempotent parabolic descent -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer

open Function Module Polynomial
open LinearHaarScaling.Internal (absE absE_eq_one absE_ne_zero)
open scoped ENNReal

universe u v

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A] {e : A}

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)
local notation "Upper" => offDiagonalCorner F e
local notation "Lower" => offDiagonalCorner F (1 - e)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [FiniteDimensional F A] [IsSemisimpleRing A] in
private theorem centralizer_complement : Subalgebra.centralizer F (Set.singleton (1 - e)) = Levi := by
  apply SetLike.ext
  intro a
  change a ∈ Subalgebra.centralizer F ({1 - e} : Set A) ↔
    a ∈ Subalgebra.centralizer F ({e} : Set A)
  rw [mem_centralizer_singleton_iff, mem_centralizer_singleton_iff,
    sub_mul, mul_sub, one_mul, mul_one, sub_right_inj]

private def lowerAdjoint (y : Levi) : Module.End F Lower :=
  upperCornerAdjoint F (e := 1 - e) ⟨y, (centralizer_complement F (e := e)).symm ▸ y.property⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [FiniteDimensional F A] [IsSemisimpleRing A] in
private theorem lowerAdjoint_apply (y : Levi) (z : Lower) :
    (lowerAdjoint F y z : A) = (y : A) * (z : A) - (z : A) * (y : A) :=
  upperCornerAdjoint_apply F _ _

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [IsSemisimpleRing A] in
private theorem charpoly_adjoint_blocks (he : IsIdempotentElem e) (y : Levi) :
    (adjointEndomorphism F (y : A)).charpoly =
      (adjointEndomorphism F y).charpoly * (upperCornerAdjoint F y).charpoly *
        (lowerAdjoint F y).charpoly := by
  let E := parabolicFourierCoordinates F he
  let S := ((adjointEndomorphism F y).prodMap (upperCornerAdjoint F y)).prodMap (lowerAdjoint F y)
  have heq : E.conj S = adjointEndomorphism F (y : A) := by
    ext x
    obtain ⟨⟨⟨m, u⟩, l⟩, rfl⟩ := E.surjective x
    rw [LinearEquiv.conj_apply_apply, E.symm_apply_apply]
    change ((adjointEndomorphism F y m : Levi) : A) + (upperCornerAdjoint F y u : A) +
      (lowerAdjoint F y l : A) = adjointEndomorphism F (y : A) ((m : A) + (u : A) + (l : A))
    rw [map_add, map_add, upperCornerAdjoint_apply, lowerAdjoint_apply]
    rfl
  rw [← heq, LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap, LinearMap.charpoly_prodMap]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSemisimpleRing A]
  [CharZero F] [FiniteDimensional F A] in
private theorem traceFormPairing_skew (y x z : A) :
    traceFormPairing F A (y * x - x * y) z = -(traceFormPairing F A x (y * z - z * y)) := by
  let B := traceFormPairing F A
  have hAssoc (a b c : A) : B (a * b) c = B a (b * c) := by
    simp only [B, traceFormPairing_apply, mul_assoc]
  have hCyc : B y (x * z) = B x (z * y) :=
    (traceFormPairing_comm y (x * z)).trans (hAssoc x z y)
  change B (y * x - x * y) z = -(B x (y * z - z * y))
  rw [map_sub, LinearMap.sub_apply, map_sub, hAssoc, hAssoc, hCyc, neg_sub]

omit [CharZero F] [FiniteDimensional F A] [IsSemisimpleRing A] in
private theorem absE_mul (a b : F) : absE (a * b) = absE a * absE b := by simp [absE]

omit [CharZero F] [FiniteDimensional F A] [IsSemisimpleRing A] in
private theorem absE_pow (a : F) (n : ℕ) : absE (a ^ n) = absE a ^ n := by simp [absE]

omit [CharZero F] [FiniteDimensional F A] [IsSemisimpleRing A] in
private theorem absE_neg_one : absE (-1 : F) = 1 := absE_eq_one (by simp)

private theorem absE_det_lowerAdjoint (he : IsIdempotentElem e) (y : Levi) :
    absE (lowerAdjoint F y).det = absE (upperCornerAdjoint F y).det := by
  let P := (traceFormPairing F A).domRestrict₁₂ Upper Lower
  have hP : P.Nondegenerate := opposite_corner_nondegenerate he isInvariantPairing_traceFormPairing
  have h₁ : Injective P := LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hP.1)
  have h₂ : Injective P.flip := LinearMap.ker_eq_bot.mp (LinearMap.separatingRight_iff_flip_ker_eq_bot.mp hP.2)
  have hRank : finrank F Upper = finrank F (Module.Dual F Lower) := by
    have hl := LinearMap.finrank_le_finrank_of_injective h₁
    have hr := LinearMap.finrank_le_finrank_of_injective h₂
    change finrank F Upper ≤ finrank F (Module.Dual F Lower) at hl
    change finrank F Lower ≤ finrank F (Module.Dual F Upper) at hr
    rw [Subspace.dual_finrank_eq] at hl hr ⊢
    exact le_antisymm hl hr
  let E := LinearEquiv.ofBijective P
    ⟨h₁, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hRank).mp h₁⟩
  have heq : E.conj (upperCornerAdjoint F y) = (-lowerAdjoint F y).dualMap := by
    ext f z
    obtain ⟨x, rfl⟩ := E.surjective f
    rw [LinearEquiv.conj_apply_apply, E.symm_apply_apply]
    change traceFormPairing F A (upperCornerAdjoint F y x : A) (z : A) =
      traceFormPairing F A (x : A) ((-(lowerAdjoint F y z) : Lower) : A)
    rw [upperCornerAdjoint_apply, Submodule.coe_neg, lowerAdjoint_apply, map_neg]
    exact traceFormPairing_skew F _ _ _
  have hDet := congrArg LinearMap.det heq
  rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.det_dualMap,
    ← neg_one_smul F (lowerAdjoint F y), LinearMap.det_smul] at hDet
  have hAbs := congrArg absE hDet
  simpa only [absE_mul F, absE_pow F, absE_neg_one F, one_pow, one_mul] using hAbs.symm

omit [CharZero F] in
private theorem absE_charpoly_coeff_zero {V : Type v} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (L : Module.End F V) : absE (L.charpoly.coeff 0) = absE L.det := by
  let b := Module.finBasis F V
  rw [← LinearMap.charpoly_toMatrix L b, ← LinearMap.det_toMatrix b,
    Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpoly]
  simp [Matrix.det_neg, absE_mul F, absE_pow F, absE_neg_one F]

variable (e) in
/-- The ambient absolute discriminant at a regular Levi element is the Levi absolute
    discriminant times the square of the upper adjoint determinant modulus. -/
def IdempotentParabolicDiscriminantStatement : Prop :=
  have := ‹CharZero F›
  have := ‹IsSemisimpleRing A›
  IsIdempotentElem e → ∀ y : Levi, (y : A) ∈ regularSet F A →
    absE (adjointEta F (y : A)) = absE (adjointEta F y) * (absE (upperCornerAdjoint F y).det) ^ 2

theorem adjointEtaAbs_idempotent :
    IdempotentParabolicDiscriminantStatement F e := by
  intro he y hy
  let U := upperCornerAdjoint F y
  let L := lowerAdjoint F y
  have hU : U.det ≠ 0 := fun h => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h)
    (LinearMap.ker_eq_bot.mpr (upperCornerAdjoint_bijective_of_mem_regularSet F he y hy).injective)
  have hL : L.det ≠ 0 := by
    intro h
    have heq := absE_det_lowerAdjoint F he y
    change absE L.det = absE U.det at heq
    rw [h] at heq
    exact absE_ne_zero hU (by simpa [absE] using heq.symm)
  have hU₀ : U.charpoly.coeff 0 ≠ 0 := by
    intro h
    have heq := absE_charpoly_coeff_zero F U
    rw [h] at heq
    exact absE_ne_zero hU (by simpa [absE] using heq.symm)
  have hL₀ : L.charpoly.coeff 0 ≠ 0 := by
    intro h
    have heq := absE_charpoly_coeff_zero F L
    rw [h] at heq
    exact absE_ne_zero hL (by simpa [absE] using heq.symm)
  have hA := (mem_regularSet_iff F (y : A)).mp hy
  have hM := (mem_regularSet_iff F y).mp (mem_regularSet_centralizer he y hy)
  have heta : adjointEta F (y : A) = adjointEta F y * U.charpoly.coeff 0 * L.charpoly.coeff 0 := by
    unfold adjointEta
    rw [← hA, ← hM]
    change (adjointEndomorphism F (y : A)).charpoly.trailingCoeff =
      (adjointEndomorphism F y).charpoly.trailingCoeff * U.charpoly.coeff 0 * L.charpoly.coeff 0
    rw [charpoly_adjoint_blocks F he y, trailingCoeff_mul, trailingCoeff_mul,
      trailingCoeff_eq_coeff_zero hU₀, trailingCoeff_eq_coeff_zero hL₀]
  rw [heta, absE_mul F, absE_mul F, absE_charpoly_coeff_zero, absE_charpoly_coeff_zero,
    absE_det_lowerAdjoint F he y, pow_two, mul_assoc]

end Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
