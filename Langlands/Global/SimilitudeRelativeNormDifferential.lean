import Langlands.Algebra.ReducedNormDifferential
import Langlands.AlgebraicGeometry.Picard.DualNumberBaseChange
import Langlands.Global.SimilitudeCentralLieSplitting
import Langlands.Global.SimilitudeRationalNormMultiplier

/-! # The differential of the relative norm and multiplier -/

noncomputable section

open scoped TensorProduct

namespace Langlands.CentralSimple.UnitaryPoints

open Langlands.AlgebraicGeometry.Picard
open Langlands.GroupScheme.SU3Root Langlands.ReducedNorm Langlands.Shimura

universe u

variable {F E B : Type u} [Field F] [Field E] [Algebra F E]
  [Ring B] [Algebra F B] [Algebra E B] [IsScalarTower F E B]
  [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]

/-- In the coefficient algebra of the center, the first-order term of the relative
norm is the reduced trace tensored with the square-zero parameter. -/
theorem relativeNorm_val_of_one_add_tmul {R : Type u} [CommRing R] [Algebra F R]
    {t : R} (ht : t * t = 0) (X : B) (x : (R ⊗[F] B)ˣ)
    (hx : (x : R ⊗[F] B) = 1 + t ⊗ₜ[F] X) :
    (relativeNorm F E B R x : E ⊗[F] R) = 1 + reducedTraceLinear E B X ⊗ₜ[F] t := by
  let e : E ⊗[F] R := (1 : E) ⊗ₜ[F] t
  have he : e * e = 0 := by
    change (Algebra.TensorProduct.includeRight : R →ₐ[F] E ⊗[F] R) t *
        (Algebra.TensorProduct.includeRight : R →ₐ[F] E ⊗[F] R) t = 0
    rw [← map_mul, ht, map_zero]
  have hsmul : e ⊗ₜ[E] X = e • ((1 : E ⊗[F] R) ⊗ₜ[E] X) := by
    change e ⊗ₜ[E] X = (e * 1) ⊗ₜ[E] X
    rw [mul_one]
  rw [relativeNorm_val, hx, map_add, map_one, tensorEquiv_tmul, hsmul,
    reducedNorm_one_add_smul_of_sq_zero E B he, reducedTraceBaseChange_tmul, one_mul]
  change 1 + ((1 : E) ⊗ₜ[F] t) * (reducedTraceLinear E B X ⊗ₜ[F] (1 : R)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

variable {k : Type u} [Field k] [Algebra k F] [Algebra k B] [IsScalarTower k F B]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

/-- First-order value of the reduced-norm component of the restricted point map. -/
theorem restrictedNormMultiplierMap_norm_of_one_add_tmul
    {R : Type u} [CommRing R] [Algebra k R]
    (σ : AlgebraInvolution k B) (τ : AlgebraInvolution F B)
    (h : ∀ a : B, σ a = τ a)
    (hτ : ∀ a : E, τ (algebraMap E B a) = algebraMap E B (conjugation F E a))
    {t : R} (ht : t * t = 0) (X : B) (g : (σ.baseChange R).similitudes)
    (hg : (g.1.1 : R ⊗[k] B) = 1 + t ⊗ₜ[k] X) :
    ((restrictedNormMultiplierMap R σ τ h hτ g).1.1 : E ⊗[F] (F ⊗[k] R)) =
      1 + reducedTraceLinear E B X ⊗ₜ[F] ((1 : F) ⊗ₜ[k] t) := by
  let f : R →ₐ[k] F ⊗[k] R := Algebra.TensorProduct.includeRight
  have ht' : f t * f t = 0 := by rw [← map_mul, ht, map_zero]
  change (relativeNorm F E B (F ⊗[k] R)
    (restrictScalarsSimilitudeMap R σ τ h g).1.1 : E ⊗[F] (F ⊗[k] R)) = _
  apply relativeNorm_val_of_one_add_tmul ht' X
  change tensorEquiv k F B R (g.1.1 : R ⊗[k] B) = _
  rw [hg, map_add, map_one, tensorEquiv_tmul]
  rfl

variable [Algebra k E] [IsScalarTower k F E]

/-- The extended center over the dual numbers, with the original epsilon retained. -/
def centerDualNumberEquiv :=
  (Algebra.TensorProduct.cancelBaseChange k F E E (DualNumber k)).trans
    (DualNumberBaseChange.tensorEquiv k E)

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
@[simp]
theorem centerDualNumberEquiv_tmul_eps (e : E) :
    centerDualNumberEquiv (k := k) (F := F)
      (e ⊗ₜ[F] ((1 : F) ⊗ₜ[k] (DualNumber.eps : DualNumber k))) =
      TrivSqZeroExt.inr e := by
  rw [centerDualNumberEquiv, AlgEquiv.trans_apply,
    Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
  change DualNumberBaseChange.tensorTo k E (e ⊗ₜ[k] DualNumber.eps) = _
  rw [DualNumberBaseChange.tensorTo_tmul, GroupScheme.GeneralLinear.DualNumber.coefficientMap_eps]
  exact TrivSqZeroExt.ext (by simp) (by simp)

/-- The dual-number kernel tests both the reduced trace and the multiplier coefficient. -/
theorem mem_restrictedNormMultiplierMap_ker_iff_of_dualNumber
    (σ : AlgebraInvolution k B) (τ : AlgebraInvolution F B)
    (h : ∀ a : B, σ a = τ a)
    (hτ : ∀ a : E, τ (algebraMap E B a) = algebraMap E B (conjugation F E a))
    (X : B) (q : k) (g : (σ.baseChange (DualNumber k)).similitudes)
    (hg : (g.1.1 : DualNumber k ⊗[k] B) = 1 + DualNumber.eps ⊗ₜ[k] X)
    (hq : (g.1.2 : DualNumber k) = 1 + TrivSqZeroExt.inr q) :
    g ∈ (restrictedNormMultiplierMap (DualNumber k) σ τ h hτ).ker ↔
      reducedTraceLinear E B X = 0 ∧ q = 0 := by
  rw [MonoidHom.mem_ker, Subtype.ext_iff]
  let p := (restrictedNormMultiplierMap (DualNumber k) σ τ h hτ g).1
  change p = (1, 1) ↔ _
  rw [Prod.ext_iff, ← Units.val_inj, ← Units.val_inj,
    ← (centerDualNumberEquiv (k := k) (F := F) (E := E)).injective.eq_iff]
  change _ ∧ (g.1.2 : DualNumber k) = 1 ↔ _
  rw [restrictedNormMultiplierMap_norm_of_one_add_tmul σ τ h hτ DualNumber.eps_mul_eps X g hg, hq]
  simp only [map_add, map_one, centerDualNumberEquiv_tmul_eps, Units.val_one]
  constructor
  · intro ⟨hr, hc⟩
    exact ⟨by simpa using congrArg (fun z : DualNumber E => z.snd) hr,
      by simpa using congrArg (fun z : DualNumber k => z.snd) hc⟩
  · rintro ⟨hr, hc⟩
    simp [hr, hc]

end Langlands.CentralSimple.UnitaryPoints

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.CentralSimple Langlands.CentralSimple.UnitaryPoints Langlands.GroupScheme.SU3Root
open scoped Langlands.Shimura.AlgebraInvolution

private theorem add_apply_eq_dualNumber_multiplier {k A : Type u}
    [Field k] [Ring A] [Algebra k A] (σ : AlgebraInvolution k A)
    {X : A} {q : k} (g : (σ.baseChange (DualNumber k)).similitudes)
    (hg : (g.1.1 : DualNumber k ⊗[k] A) = 1 + DualNumber.eps ⊗ₜ[k] X)
    (hq : (g.1.2 : DualNumber k) = 1 + TrivSqZeroExt.inr q) :
    X + σ X = algebraMap k A q := by
  have h := ((σ.baseChange (DualNumber k)).mem_similitudes_iff _).mp g.2
  rw [hg, hq, AlgebraInvolution.apply_add, AlgebraInvolution.apply_one,
    AlgebraInvolution.baseChange_tmul] at h
  simp only [add_mul, mul_add, mul_one, one_mul,
    Algebra.TensorProduct.tmul_mul_tmul, DualNumber.eps_mul_eps, TensorProduct.zero_tmul,
    add_zero, map_add] at h
  rw [add_assoc, ← TensorProduct.tmul_add] at h
  have h₁ := add_left_cancel h
  let coeff := (TensorProduct.lid k A).toLinearMap ∘ₗ (TrivSqZeroExt.sndHom k k).rTensor A
  have h₂ := congrArg coeff h₁
  change coeff (DualNumber.eps ⊗ₜ[k] (X + σ X)) =
    coeff (TrivSqZeroExt.inr q ⊗ₜ[k] (1 : A)) at h₂
  simpa [coeff, LinearMap.rTensor_tmul, Algebra.smul_def] using h₂

variable {B : Type} [Ring B] [Algebra ℚ B] [IsSimpleRing B] [FiniteDimensional ℚ B]
variable (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind)

private theorem trace_multiplier_eq_zero_iff (X : B) (q : ℚ)
    (g : (σ.baseChange (DualNumber ℚ)).similitudes)
    (hg : (g.1.1 : DualNumber ℚ ⊗[ℚ] B) = 1 + DualNumber.eps ⊗ₜ[ℚ] X)
    (hq : (g.1.2 : DualNumber ℚ) = 1 + TrivSqZeroExt.inr q) :
    reducedTraceLinear (RationalCenter B) B X = 0 ∧ q = 0 ↔
      X ∈ σ.rationalSpecialUnitaryLie := by
  rw [σ.mem_rationalSpecialUnitaryLie_iff, eq_neg_iff_add_eq_zero, add_comm (σ X) X,
    σ.add_apply_eq_dualNumber_multiplier g hg hq,
    map_eq_zero_iff _ (algebraMap ℚ B).injective, and_comm]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The kernel of the rational norm-multiplier map on first-order points has
the trace-orthogonal skew subspace as its space of directions. -/
theorem mem_rationalNormMultiplierMap_ker_iff_of_dualNumber (X : B) (q : ℚ)
    (g : (σ.baseChange (DualNumber ℚ)).similitudes)
    (hg : (g.1.1 : DualNumber ℚ ⊗[ℚ] B) = 1 + DualNumber.eps ⊗ₜ[ℚ] X)
    (hq : (g.1.2 : DualNumber ℚ) = 1 + TrivSqZeroExt.inr q) :
    g ∈ (σ.rationalNormMultiplierMap hσ (DualNumber ℚ)).ker ↔
      X ∈ σ.rationalSpecialUnitaryLie := by
  let := σ.isQuadraticExtension_rationalFixedCenter hσ
  let : Algebra σ.rationalFixedCenter B := σ.rationalFixedCenterAlgebra
  let := σ.rationalFixedCenterRatTower
  let := σ.rationalFixedCenterTower
  exact (mem_restrictedNormMultiplierMap_ker_iff_of_dualNumber
    (F := σ.rationalFixedCenter) (E := RationalCenter B)
    σ σ.overRationalFixedCenter
    (fun _ => rfl) (σ.apply_center_eq_conjugation hσ) X q g hg hq).trans
      (σ.trace_multiplier_eq_zero_iff X q g hg hq)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The same kernel identification for a hermitian twist, using the common
restricted norm-multiplier target. -/
theorem mem_rationalTwistNormMultiplierMap_ker_iff_of_dualNumber
    (a : Bˣ) (ha : σ (a : B) = a) (X : B) (q : ℚ)
    (g : ((σ.hermitianTwist a ha).baseChange (DualNumber ℚ)).similitudes)
    (hg : (g.1.1 : DualNumber ℚ ⊗[ℚ] B) = 1 + DualNumber.eps ⊗ₜ[ℚ] X)
    (hq : (g.1.2 : DualNumber ℚ) = 1 + TrivSqZeroExt.inr q) :
    g ∈ (σ.rationalTwistNormMultiplierMap hσ (DualNumber ℚ) a ha).ker ↔
      X ∈ (σ.hermitianTwist a ha).rationalSpecialUnitaryLie := by
  let := σ.isQuadraticExtension_rationalFixedCenter hσ
  let : Algebra σ.rationalFixedCenter B := σ.rationalFixedCenterAlgebra
  let := σ.rationalFixedCenterRatTower
  let := σ.rationalFixedCenterTower
  let τ := σ.overRationalFixedCenter
  exact (mem_restrictedNormMultiplierMap_ker_iff_of_dualNumber
    (F := σ.rationalFixedCenter) (E := RationalCenter B)
    (σ.hermitianTwist a ha)
    (τ.adjoint a ha) (fun _ => rfl) (adjoint_apply_center _ _ _ (σ.apply_center_eq_conjugation hσ))
    X q g hg hq).trans ((σ.hermitianTwist a ha).trace_multiplier_eq_zero_iff X q g hg hq)

end Langlands.Shimura.AlgebraInvolution
