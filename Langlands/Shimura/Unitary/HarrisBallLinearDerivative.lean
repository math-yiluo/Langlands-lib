import Langlands.Shimura.Unitary.HarrisBallPolynomialOrbitDerivative
import Langlands.Shimura.Unitary.HarrisBallPolynomialTangentLinear
import Langlands.Shimura.Unitary.HarrisBallInducedContinuity
import Langlands.Shimura.Unitary.HarrisUnitaryLieRealForm

/-! # The complex-linear infinitesimal action on polynomial vectors -/

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "M" => I → A
local notation "P" => MvPolynomial (Fin r) ℂ
local notation "R" => MvPolynomial (BallLeviVariable r) ℂ
local notation "L²" => Lp F 2 (ballMeasure r)
local notation "G" => HarrisUnitaryGroup (r + 1) I d
local notation "S" => HarrisUnitaryLieModel (r + 1) I d
local notation "L" => HarrisUnitaryLieAlgebra (r + 1) I

omit [Fintype I] in
variable (r d) in
/-- The distinguished factor of the norm-one group in signature `(r, 1)`. -/
def ballUnitaryMatrix : G →* A where
  toFun g := harrisUnitaryMatrix g d
  map_one' := rfl
  map_mul' _ _ := rfl

omit [Fintype I] in
theorem continuous_ballUnitaryMatrix : Continuous (ballUnitaryMatrix r d) :=
  (continuous_apply d).comp (Units.continuous_val.comp continuous_subtype_val)

omit [Fintype I] in
theorem ballUnitaryMatrix_inv (g : G) : (ballUnitaryMatrix r d g)⁻¹ = ballUnitaryMatrix r d g⁻¹ :=
  Matrix.inv_eq_left_inv (by rw [← map_mul, inv_mul_cancel, map_one])

omit [Fintype I] in
variable (d) in
/-- The invariant `L²` action of the norm-one group through the distinguished factor. -/
def ballUnitaryAction (τ : BallLeviAction r F) : G →* (L² →L[ℂ] L²) :=
  ballInduced (ballUnitaryMatrix r d) harrisUnitaryMatrix_preserves_signature τ.stabilizerAction

theorem firstCountableTopology_harrisBallUnitaryGroup : FirstCountableTopology G := by
  let _ : FirstCountableTopology A := by
    change FirstCountableTopology (Fin (r + 1) → Fin (r + 1) → ℂ)
    infer_instance
  let _ : FirstCountableTopology M := inferInstance
  let _ : FirstCountableTopology Mᵐᵒᵖ :=
    (MulOpposite.opHomeomorph : M ≃ₜ Mᵐᵒᵖ).symm.isInducing.firstCountableTopology
  have h : Topology.IsInducing (Units.embedProduct M) := Units.isInducing_embedProduct
  let _ : FirstCountableTopology Mˣ := h.firstCountableTopology
  exact TopologicalSpace.Subtype.firstCountableTopology
    ((harrisArchimedeanInvolution (r + 1) I d).unitary : Set Mˣ)

theorem continuous_ballUnitaryAction (τ : BallLeviAction r F) :
    Continuous (fun p : G × L² => ballUnitaryAction d τ p.1 p.2) := by
  let _ : FirstCountableTopology G := firstCountableTopology_harrisBallUnitaryGroup
  exact continuous_ballInduced _ _ continuous_ballUnitaryMatrix _

variable (W : BallSectionWeight r F)

local notation "E" => ballPolynomialDomain W

/-- A weighted scalar polynomial times a constant vector, in the polynomial domain. -/
abbrev ballPolynomialGenerator (p : P) (v : F) : E :=
  ⟨ballPolynomialToLp W p v, ballPolynomialToLp_mem_ballPolynomialDomain W p v⟩

omit [Fintype I] [DecidableEq I] in
theorem ballPolynomialDomain_linear_ext {N : Type*} [AddCommGroup N] [Module ℂ N]
    {f g : E →ₗ[ℂ] N}
    (h : ∀ p v, f (ballPolynomialGenerator W p v) = g (ballPolynomialGenerator W p v)) :
    f = g := by
  have he : E ≤ (f.eqLocus g).map (ballPolynomialDomain W).subtype := calc
    E = Submodule.span ℂ (Set.range fun pv : P × F => ballPolynomialToLp W pv.1 pv.2) :=
      ballPolynomialDomain_eq_span W
    _ ≤ (f.eqLocus g).map (ballPolynomialDomain W).subtype := Submodule.span_le.mpr (by
      rintro _ ⟨⟨p, v⟩, rfl⟩
      exact ⟨ballPolynomialGenerator W p v, LinearMap.mem_eqLocus.mpr (h p v), rfl⟩)
  apply LinearMap.ext
  intro v
  obtain ⟨u, hu, huv⟩ := he v.property
  have huv' : u = v := Subtype.ext huv
  exact LinearMap.mem_eqLocus.mp (huv' ▸ hu)

variable (τ : BallLeviAction r F) (hτ : τ.IsRegular)
variable (hW : ∀ z, W.toFun z = τ.toFun (ballLeviTrivialization z))

private theorem hasDerivAt_ballUnitaryMatrix_inv {γ : ℝ → G} {Y : L}
    (hγ : IsHarrisUnitaryTangent γ Y) (i j : Fin (r + 1)) :
    HasDerivAt (fun t => (ballUnitaryMatrix r d (γ t))⁻¹ i j) ((-Y.matrices d) i j) 0 := by
  let σ := harrisArchimedeanInvolution (r + 1) I d
  let B : M →L[ℝ] ℂ :=
    ((Matrix.entryLinearMap ℝ ℂ i j ∘ₗ LinearMap.proj d).comp σ.linear).toContinuousLinearMap
  have hd := B.hasFDerivAt.comp_hasDerivAt 0 hγ.hasDerivAt_matrix
  change HasDerivAt (fun t => σ (harrisUnitaryMatrix (γ t)) d i j) (σ Y.matrices d i j) 0 at hd
  have hY : σ Y.matrices = -Y.matrices := mem_harrisUnitaryLieModel_iff.mp hγ.mem_lieModel
  rw [hY] at hd
  have hInv (g : G) : σ (harrisUnitaryMatrix g) d = (ballUnitaryMatrix r d g)⁻¹ := by
    rw [ballUnitaryMatrix_inv]
    exact congrFun (harrisArchimedeanInvolution_harrisUnitaryMatrix g) d
  simpa only [hInv, Pi.neg_apply] using hd

private def ballTangentDerivative {γ : ℝ → G} {Y : L}
    (hγ : IsHarrisUnitaryTangent γ Y) : Module.End ℂ E :=
  ballPolynomialOrbitDerivative τ W hτ hW
    (fun t => harrisUnitaryMatrix_preserves_signature (γ t))
    (by change ballUnitaryMatrix r d (γ 0) = 1; rw [hγ.1, map_one])
    (hγ.2 d) (hasDerivAt_ballUnitaryMatrix_inv hγ)

private theorem ballTangentDerivative_apply_polynomial {γ : ℝ → G} {Y : L}
    (hγ : IsHarrisUnitaryTangent γ Y) {n : ℕ} (q : Fin n → R) (T : Fin n → F →L[ℂ] F)
    (hT : ∀ a ∈ ballComplexLeviSet r,
      τ.toFun a = ∑ i, MvPolynomial.eval (ballLeviEntries a) (q i) • T i)
    (p : P) (v : F) :
    (ballTangentDerivative W τ hτ hW hγ (ballPolynomialGenerator W p v) : L²) =
      ballWeightedPolynomialTangentLinear W q T p v (Y.matrices d) := by
  rw [ballWeightedPolynomialTangentLinear_apply]
  exact ballPolynomialOrbitDerivative_apply_polynomial τ W hτ hW q T hT
    (fun t => harrisUnitaryMatrix_preserves_signature (γ t)) _
    (hγ.2 d) (hasDerivAt_ballUnitaryMatrix_inv hγ) p v

private theorem hasDerivAt_ballTangentDerivative {γ : ℝ → G} {Y : L}
    (hγ : IsHarrisUnitaryTangent γ Y) (v : E) :
    HasDerivAt (fun t => ballUnitaryAction d τ (γ t) (v : L²))
      (ballTangentDerivative W τ hτ hW hγ v : L²) 0 :=
  hasDerivAt_ballPolynomialOrbitDerivative τ W hτ hW
    (fun t => harrisUnitaryMatrix_preserves_signature (γ t)) _
    (hγ.2 d) (hasDerivAt_ballUnitaryMatrix_inv hγ) v

private def realDerivative (Y : S) : Module.End ℂ E :=
  ballTangentDerivative W τ hτ hW (isHarrisUnitaryTangent_exp Y)

private theorem realDerivative_apply_polynomial (Y : S) {n : ℕ}
    (q : Fin n → R) (T : Fin n → F →L[ℂ] F)
    (hT : ∀ a ∈ ballComplexLeviSet r,
      τ.toFun a = ∑ i, MvPolynomial.eval (ballLeviEntries a) (q i) • T i)
    (p : P) (v : F) :
    (realDerivative W τ hτ hW Y (ballPolynomialGenerator W p v) : L²) =
      ballWeightedPolynomialTangentLinear W q T p v ((Y : M) d) :=
  ballTangentDerivative_apply_polynomial W τ hτ hW (isHarrisUnitaryTangent_exp Y) q T hT p v

/-- The real-linear orbit derivative on the exponential Lie model. -/
def ballPolynomialRealDerivative : S →ₗ[ℝ] Module.End ℂ E where
  toFun := realDerivative W τ hτ hW
  map_add' Y Z := by
    have hreg := hτ
    obtain ⟨n, q, T, hT⟩ := hreg
    apply ballPolynomialDomain_linear_ext W
    intro p v
    apply Subtype.ext
    simp only [LinearMap.add_apply, Submodule.coe_add,
      realDerivative_apply_polynomial W τ hτ hW _ q T hT p v, Pi.add_apply, map_add]
  map_smul' c Y := by
    have hreg := hτ
    obtain ⟨n, q, T, hT⟩ := hreg
    apply ballPolynomialDomain_linear_ext W
    intro p v
    apply Subtype.ext
    change (realDerivative W τ hτ hW (c • Y) (ballPolynomialGenerator W p v) : L²) =
      c • (realDerivative W τ hτ hW Y (ballPolynomialGenerator W p v) : L²)
    rw [realDerivative_apply_polynomial W τ hτ hW _ q T hT p v,
      realDerivative_apply_polynomial W τ hτ hW _ q T hT p v]
    exact (ballWeightedPolynomialTangentLinear W q T p v).map_smul_of_tower c ((Y : M) d)

local notation "realForm" => harrisUnitaryLieRealForm (r + 1) I d

/-- The complex-linear extension of the real orbit derivative. -/
def ballPolynomialComplexDerivative : L →ₗ[ℂ] Module.End ℂ E :=
  (realForm).linearExtend (B := Module.End ℂ E) (ballPolynomialRealDerivative W τ hτ hW (d := d))

theorem ballPolynomialComplexDerivative_apply_polynomial (Y : L) {n : ℕ}
    (q : Fin n → R) (T : Fin n → F →L[ℂ] F)
    (hT : ∀ a ∈ ballComplexLeviSet r,
      τ.toFun a = ∑ i, MvPolynomial.eval (ballLeviEntries a) (q i) • T i)
    (p : P) (v : F) :
    (ballPolynomialComplexDerivative W τ hτ hW (d := d) Y (ballPolynomialGenerator W p v) : L²) =
      ballWeightedPolynomialTangent W q T (Y.matrices d) p v := by
  rw [← ballWeightedPolynomialTangentLinear_apply, ballPolynomialComplexDerivative,
    Langlands.ComplexRealForm.linearExtend_apply]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add, Submodule.coe_smul]
  change (realDerivative W τ hτ hW ((realForm).re Y) (ballPolynomialGenerator W p v) : L²) +
    Complex.I • (realDerivative W τ hτ hW ((realForm).im Y) (ballPolynomialGenerator W p v) : L²) = _
  rw [realDerivative_apply_polynomial W τ hτ hW _ q T hT p v,
    realDerivative_apply_polynomial W τ hτ hW _ q T hT p v, ← map_smul, ← map_add]
  congr 1
  exact congrArg (fun X : L => X.matrices d) ((realForm).incl_re_add_I_smul_incl_im Y)

theorem hasDerivAt_ballUnitaryAction_polynomial {γ : ℝ → G} {Y : L}
    (hγ : IsHarrisUnitaryTangent γ Y) (v : E) :
    HasDerivAt (fun t => ballUnitaryAction d τ (γ t) (v : L²))
      (ballPolynomialComplexDerivative W τ hτ hW (d := d) Y v : L²) 0 := by
  have he : ballPolynomialComplexDerivative W τ hτ hW (d := d) Y =
      ballTangentDerivative W τ hτ hW hγ := by
    have hreg := hτ
    obtain ⟨n, q, T, hT⟩ := hreg
    apply ballPolynomialDomain_linear_ext W
    intro p w
    apply Subtype.ext
    rw [ballPolynomialComplexDerivative_apply_polynomial W τ hτ hW Y q T hT p w,
      ballTangentDerivative_apply_polynomial W τ hτ hW hγ q T hT p w,
      ballWeightedPolynomialTangentLinear_apply]
  rw [he]
  exact hasDerivAt_ballTangentDerivative W τ hτ hW hγ v

end Langlands.Shimura
