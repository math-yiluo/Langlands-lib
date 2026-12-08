import Langlands.Global.UnitarySimilitudeInnerTwistCovolumeStatement
import Langlands.Shimura.Unitary.InvolutionBaseChangeTower
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # Transport of similitude slices by algebra equivalences -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Global Langlands.QuotientIntegration

variable {A B : Type} [Ring A] [Ring B] [Algebra ℚ A] [Algebra ℚ B]
  (σ : AlgebraInvolution ℚ A) (τ : AlgebraInvolution ℚ B)

section Points

variable (R : Type) [CommRing R] [Algebra ℚ R] [TopologicalSpace R]

local notation "AR" => R ⊗[ℚ] A
local notation "BR" => R ⊗[ℚ] B

private theorem continuous_similitudePointsEquiv (e : AR ≃ₐ[R] BR)
    (he : ∀ x, e (σ.baseChange R x) = τ.baseChange R (e x)) :
    @Continuous (σ.Points R) (τ.Points R) inferInstance inferInstance
      (similitudesEquiv (σ.baseChange R) (τ.baseChange R) e he) := by
  let : TopologicalSpace AR := moduleTopology R AR
  let : TopologicalSpace BR := moduleTopology R BR
  let : ContinuousAdd BR := IsModuleTopology.toContinuousAdd R BR
  have h : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  exact (((h.units_map e.toMonoidHom).comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _

/-- An algebra equivalence between the scalar extensions, intertwining the
involutions, induces a continuous isomorphism on similitude points. -/
def similitudePointsContinuousEquiv (e : AR ≃ₐ[R] BR)
    (he : ∀ x, e (σ.baseChange R x) = τ.baseChange R (e x)) :
    σ.Points R ≃ₜ* τ.Points R where
  toMulEquiv := similitudesEquiv (σ.baseChange R) (τ.baseChange R) e he
  continuous_toFun := continuous_similitudePointsEquiv σ τ R e he
  continuous_invFun := continuous_similitudePointsEquiv τ σ R e.symm
    (equiv_symm_involution (σ.baseChange R) (τ.baseChange R) e he)

@[simp]
theorem similitudePointsContinuousEquiv_multiplier (e : AR ≃ₐ[R] BR)
    (he : ∀ x, e (σ.baseChange R x) = τ.baseChange R (e x)) (x : σ.Points R) :
    Points.multiplier τ R (similitudePointsContinuousEquiv σ τ R e he x) =
      Points.multiplier σ R x :=
  similitudesEquiv_multiplier _ _ e he x

end Points

section Real

variable (e : (ℝ ⊗[ℚ] A) ≃ₐ[ℝ] (ℝ ⊗[ℚ] B))
  (he : ∀ x, e (σ.baseChange ℝ x) = τ.baseChange ℝ (e x))

local notation "f" => similitudePointsContinuousEquiv σ τ ℝ e he

/-- The point isomorphism restricts to the real slices because it
preserves the multiplier. -/
def similitudeRealSliceEquiv : σ.realSlice ≃ₜ* τ.realSlice :=
  subgroupContinuousMulEquiv f _ _ fun x => by
    change (Points.multiplier τ ℝ (f x)) ^ 2 = 1 ↔ (Points.multiplier σ ℝ x) ^ 2 = 1
    rw [similitudePointsContinuousEquiv_multiplier]

private theorem similitudePointsContinuousEquiv_scalar (r : ℝˣ) :
    f (σ.realScalarPoint r) = τ.realScalarPoint r :=
  Subtype.ext (Prod.ext (Units.ext (e.commutes (r : ℝ))) (Units.ext rfl))

theorem similitudeRealSliceEquiv_projection (x : σ.Points ℝ) :
    similitudeRealSliceEquiv σ τ e he (σ.sliceProjection x) = τ.sliceProjection (f x) := by
  have hscale : τ.sliceScale (f x) = σ.sliceScale x := by
    apply Units.ext
    simp only [sliceScale, Units.val_mk0, similitudePointsContinuousEquiv_multiplier]
  apply Subtype.ext
  change f ((σ.realScalarPoint (σ.sliceScale x))⁻¹ * x) =
    (τ.realScalarPoint (τ.sliceScale (f x)))⁻¹ * f x
  rw [_root_.map_mul, _root_.map_inv, similitudePointsContinuousEquiv_scalar, hscale]

end Real

section Rational

variable (e : A ≃ₐ[ℚ] B) (he : ∀ x, e (σ x) = τ (e x))

include he in
/-- The extension of an intertwining rational algebra equivalence still
intertwines the involutions. -/
theorem baseChange_congr_involution (R : Type) [CommRing R] [Algebra ℚ R]
    (x : R ⊗[ℚ] A) :
    Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) e (σ.baseChange R x) =
      τ.baseChange R (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) e x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    simp only [baseChange_tmul, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    exact congrArg (fun z : B => r ⊗ₜ[ℚ] z) (he a)
  | add x y hx hy => simp only [_root_.map_add, hx, hy]

local notation "eR" R:max => Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) e

private theorem similitudePointsContinuousEquiv_diagonal (R : Type)
    [CommRing R] [Algebra ℚ R] [TopologicalSpace R] (x : σ.similitudes) :
    similitudePointsContinuousEquiv σ τ R (eR R) (baseChange_congr_involution σ τ e he R)
      (σ.diagonalPoints R x) = τ.diagonalPoints R (similitudesEquiv σ τ e he x) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change (eR R) ((1 : R) ⊗ₜ[ℚ] (σ.underlyingUnit x : A)) =
      (1 : R) ⊗ₜ[ℚ] e (σ.underlyingUnit x : A)
    rfl
  · exact Units.ext rfl

/-- The adelic slice equivalence from an intertwining rational algebra
equivalence. Its factors are the real slice and finite point equivalences. -/
def similitudeAdelicSliceEquiv : σ.SlicePoints ≃ₜ* τ.SlicePoints := by
  let r := similitudeRealSliceEquiv σ τ (eR ℝ) (baseChange_congr_involution σ τ e he ℝ)
  let f := similitudePointsContinuousEquiv σ τ (FiniteAdeles ℚ)
    (eR (FiniteAdeles ℚ)) (baseChange_congr_involution σ τ e he (FiniteAdeles ℚ))
  exact ⟨r.toMulEquiv.prodCongr f.toMulEquiv, r.continuous.prodMap f.continuous,
    r.symm.continuous.prodMap f.symm.continuous⟩

theorem similitudeAdelicSliceEquiv_rational (x : σ.similitudes) :
    similitudeAdelicSliceEquiv σ τ e he (σ.rationalSlicePoint x) =
      τ.rationalSlicePoint (similitudesEquiv σ τ e he x) := by
  apply Prod.ext
  · change similitudeRealSliceEquiv σ τ (eR ℝ) (baseChange_congr_involution σ τ e he ℝ)
      (σ.sliceProjection (σ.diagonalPoints ℝ x)) =
      τ.sliceProjection (τ.diagonalPoints ℝ (similitudesEquiv σ τ e he x))
    rw [similitudeRealSliceEquiv_projection, similitudePointsContinuousEquiv_diagonal]
  · exact similitudePointsContinuousEquiv_diagonal σ τ e he (FiniteAdeles ℚ) x

theorem similitudeAdelicSliceEquiv_map_rational :
    σ.rationalSliceSubgroup.map (similitudeAdelicSliceEquiv σ τ e he).toMonoidHom =
      τ.rationalSliceSubgroup := by
  ext x
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨similitudesEquiv σ τ e he z, (similitudeAdelicSliceEquiv_rational σ τ e he z).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := (similitudesEquiv σ τ e he).surjective z
    exact ⟨σ.rationalSlicePoint w, ⟨w, rfl⟩, similitudeAdelicSliceEquiv_rational σ τ e he w⟩

end Rational

end Langlands.Shimura.AlgebraInvolution
