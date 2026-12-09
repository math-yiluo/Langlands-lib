import Langlands.Shimura.PEL.HarrisSmallSignatureCharts
import Langlands.Shimura.PEL.HarrisKottwitzRealTests
import Langlands.Shimura.Unitary.HarrisInnerFormLevels

/-! # Similitude points on a small presentation of the unitary datum -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisSmallUnitaryData

open NumberField _root_.Algebra AlgebraInvolution
open scoped TensorProduct

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n} (S : HarrisSmallUnitaryData D)

local notation "σ₀" => S.datum.rationalInvolution
local notation "σ" => D.rationalInvolution

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Extend the rational algebra equivalence to the chosen test algebra. -/
def rationalTensorEquiv : R ⊗[ℚ] S.algebra ≃ₐ[R] R ⊗[ℚ] A :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) S.algebraEquiv

omit [IsScalarTower ℚ E A] in
@[simp]
theorem rationalTensorEquiv_tmul (r : R) (a : S.algebra) :
    S.rationalTensorEquiv R (r ⊗ₜ a) = r ⊗ₜ S.algebraEquiv a := rfl

theorem rationalTensorEquiv_involution (x : R ⊗[ℚ] S.algebra) :
    S.rationalTensorEquiv R ((σ₀).baseChange R x) = (σ).baseChange R (S.rationalTensorEquiv R x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    change S.rationalTensorEquiv R (r ⊗ₜ σ₀ a) =
      (σ).baseChange R (S.rationalTensorEquiv R (r ⊗ₜ a))
    simp only [rationalTensorEquiv_tmul, baseChange_tmul, SecondKindInvolution.rationalInvolution_apply,
      S.map_involution]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The arithmetic similitudes correspond under the involution-preserving algebra isomorphism. -/
def rationalSimilitudesEquiv : (σ₀).similitudes ≃* (σ).similitudes :=
  similitudesEquiv σ₀ σ S.algebraEquiv S.map_involution

/-- The isomorphism of point groups over any rational test algebra. -/
def pointEquiv : (σ₀).Points R ≃* (σ).Points R :=
  similitudesEquiv ((σ₀).baseChange R) ((σ).baseChange R) (S.rationalTensorEquiv R)
    (S.rationalTensorEquiv_involution R)

@[simp]
theorem pointEquiv_multiplier (g : (σ₀).Points R) :
    Points.multiplier σ R (S.pointEquiv R g) = Points.multiplier σ₀ R g := rfl

/-- For a topological test algebra, the point group isomorphism is a homeomorphism. -/
def pointHomeomorph [TopologicalSpace R] : (σ₀).Points R ≃ₜ* (σ).Points R :=
  pointsHomeomorphOfEquiv σ₀ σ (S.rationalTensorEquiv R) (S.rationalTensorEquiv_involution R)

@[simp]
theorem pointHomeomorph_apply [TopologicalSpace R] (g : (σ₀).Points R) :
    S.pointHomeomorph R g = S.pointEquiv R g := rfl

theorem pointEquiv_diagonal (g : (σ₀).similitudes) :
    S.pointEquiv R ((σ₀).diagonalPoints R g) = (σ).diagonalPoints R (S.rationalSimilitudesEquiv g) := by
  apply Subtype.ext
  exact Prod.ext (Units.ext rfl) (Units.ext rfl)

variable {R} {T : Type*} [CommRing T] [Algebra ℚ T]

omit [IsScalarTower ℚ E A] in
theorem rationalTensorEquiv_changeCoefficients (f : R →ₐ[ℚ] T) (x : R ⊗[ℚ] S.algebra) :
    S.rationalTensorEquiv T (changeCoefficients f x) = changeCoefficients f (S.rationalTensorEquiv R x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r a => simp only [changeCoefficients_tmul, rationalTensorEquiv_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem pointEquiv_pointsMap (f : R →ₐ[ℚ] T) (g : (σ₀).Points R) :
    S.pointEquiv T ((σ₀).pointsMap f g) = (σ).pointsMap f (S.pointEquiv R g) := by
  apply Subtype.ext
  refine Prod.ext (Units.ext ?_) (Units.ext rfl)
  exact S.rationalTensorEquiv_changeCoefficients f (g.val.1 : R ⊗[ℚ] S.algebra)

open KottwitzReal

@[simp]
theorem pointEquiv_realElement (g : (σ₀).Points ℝ) :
    (S.pointEquiv ℝ g).realElement = S.rationalTensorEquiv ℝ g.realElement := rfl

@[simp]
theorem pointEquiv_scalarPoint (r : ℝˣ) : S.pointEquiv ℝ (scalarPoint σ₀ r) = scalarPoint σ r := by
  apply Subtype.ext
  refine Prod.ext (Units.ext ?_) (Units.ext rfl)
  exact (S.rationalTensorEquiv ℝ).commutes (r : ℝ)

/-- Restrict the real comparison to the full slice of multipliers of absolute value one. -/
def normOneHomeomorph : normOne σ₀ ≃ₜ* normOne σ :=
  ContinuousMulEquiv.mk' ((S.pointHomeomorph ℝ).toHomeomorph.subtype fun _ => Iff.rfl)
    fun g h => Subtype.ext (_root_.map_mul (S.pointHomeomorph ℝ) g.val h.val)

@[simp]
theorem normOneHomeomorph_val (g : normOne σ₀) :
    (S.normOneHomeomorph g).val = S.pointEquiv ℝ g.val := rfl

@[simp]
theorem scale_pointEquiv (g : (σ₀).Points ℝ) : scale σ (S.pointEquiv ℝ g) = scale σ₀ g := by
  apply Units.ext
  rfl

@[simp]
theorem normOneHomeomorph_normalized (g : (σ₀).Points ℝ) :
    S.normOneHomeomorph (normalized σ₀ g) = normalized σ (S.pointEquiv ℝ g) := by
  apply Subtype.ext
  change S.pointEquiv ℝ ((scalarPoint σ₀ (scale σ₀ g))⁻¹ * g) =
    (scalarPoint σ (scale σ (S.pointEquiv ℝ g)))⁻¹ * S.pointEquiv ℝ g
  rw [_root_.map_mul, map_inv, pointEquiv_scalarPoint, scale_pointEquiv]

variable [IsScalarTower E F A]
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

theorem realMatrixEquiv_apply (x : ℝ ⊗[ℚ] S.algebra) (τ : S.realField →+* ℝ) :
    S.datum.realMatrixEquiv (S.charts C) x τ =
      D.realMatrixEquiv C (S.rationalTensorEquiv ℝ x) (S.realEmbeddingEquiv τ) := by
  let : Algebra S.realField ℝ := τ.toAlgebra
  let : Algebra E ℝ := (S.realEmbeddingEquiv τ).toAlgebra
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul r a =>
    change (S.charts C).realMatrixEquiv S.datum.totallyRealBasis (r ⊗ₜ a) τ =
      C.realMatrixEquiv D.totallyRealBasis (S.rationalTensorEquiv ℝ (r ⊗ₜ a)) (S.realEmbeddingEquiv τ)
    rw [rationalTensorEquiv_tmul, HarrisSignatureCharts.realMatrixEquiv_tmul,
      HarrisSignatureCharts.realMatrixEquiv_tmul]
    rfl

theorem pointMatrices_pointEquiv (g : (σ₀).Points ℝ) (τ : S.realField →+* ℝ) :
    pointMatrices S.datum (S.charts C) g τ =
      pointMatrices D C (S.pointEquiv ℝ g) (S.realEmbeddingEquiv τ) :=
  S.realMatrixEquiv_apply C g.realElement τ

end Langlands.Shimura.PEL.HarrisSmallUnitaryData
