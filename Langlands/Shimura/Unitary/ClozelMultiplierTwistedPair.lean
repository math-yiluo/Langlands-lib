import Langlands.Representation.Twist.AdmissibilityProof
import Langlands.Representation.Twist.SubquotientProof
import Langlands.Shimura.Unitary.ClozelAutomorphicMultiplierTwist
import Langlands.Shimura.Unitary.SimilitudeAutomorphicGKModule
import Langlands.Shimura.Unitary.SimilitudePairChart

/-! # The pair and finite actions after the multiplier norm twist -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Matrix TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Langlands.Shimura.CentralSimpleUnitaryData

attribute [local instance 100] LieRing.ofAssociativeRing

open AlgebraInvolution Langlands.Archimedean Langlands.FiniteVectors

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "P" => D.archimedeanPair C
local notation "K" => D.archimedeanCentralizer C
local notation "χ" => D.clozelMultiplierNormOnPoints
local notation "dχ" => D.clozelMultiplierLieCharacter C

/-- The norm twist on the actual archimedean centralizer. -/
def clozelCompactMultiplierCharacter (e : ℕ) : K →ₜ* ℂˣ where
  toMonoidHom := (χ e).toMonoidHom.comp ((MonoidHom.inl _ _).comp (K).subtype)
  continuous_toFun := (χ e).continuous.comp (continuous_subtype_val.prodMk continuous_const)

/-- The norm twist on the finite adelic group. -/
def clozelFiniteMultiplierCharacter (e : ℕ) : D.rationalInvolution.FiniteAdelicPoints →ₜ* ℂˣ where
  toMonoidHom := (χ e).toMonoidHom.comp (MonoidHom.inr _ _)
  continuous_toFun := (χ e).continuous.comp (continuous_const.prodMk continuous_id)

local notation "χK" => D.clozelCompactMultiplierCharacter C
local notation "χf" => D.clozelFiniteMultiplierCharacter

omit [IsScalarTower E F A] in
set_option maxHeartbeats 850000 in
theorem isOpen_ker_clozelFiniteMultiplierCharacter (e : ℕ) :
    IsOpen (((χf e).toMonoidHom.ker :
      Subgroup D.rationalInvolution.FiniteAdelicPoints) : Set D.rationalInvolution.FiniteAdelicPoints) := by
  have := D.finite_rat
  obtain ⟨L, hL⟩ := D.clozelMultiplierNormOnPoints_exists_open_finite e
  exact Subgroup.isOpen_mono (H₁ := L.toSubgroup) (fun g hg => hL g hg) L.isOpen

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (π : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- Shift the Lie action by the scalar differential of the norm twist. -/
def clozelMultiplierLieTwist (e : ℕ) : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V :=
  ((UniversalEnvelopingAlgebra.lift ℂ π).comp
    (D.clozelMultiplierEnvelopingShift C e).toAlgHom).toLieHom.comp (UniversalEnvelopingAlgebra.ι ℂ)

set_option maxHeartbeats 850000 in
theorem clozelMultiplierLieTwist_apply (e : ℕ) (X : D.complexLieAlgebra) (v : V) :
    D.clozelMultiplierLieTwist C π e X v = π X v + dχ e X • v := by
  change UniversalEnvelopingAlgebra.lift ℂ π
    (D.clozelMultiplierEnvelopingShift C e (UniversalEnvelopingAlgebra.ι ℂ X)) v = _
  rw [D.clozelMultiplierEnvelopingShift_ι C, map_add, LinearMap.add_apply,
    AlgHom.commutes, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

set_option maxHeartbeats 850000 in
private theorem multiplierLieCharacter_ad (e : ℕ) (k : K) (X : D.complexLieAlgebra) :
    dχ e ((P).ad k X) = dχ e X := by
  let φ := D.complexLieChartEquiv C
  change (e : ℂ) / 2 * (φ ((P).ad k X)).factor = (e : ℂ) / 2 * (φ X).factor
  rw [D.complexLieChartEquiv_archimedeanAdjoint C]
  change (e : ℂ) / 2 * (harrisAd n (E →+* ℝ) C.distinguished
    (D.archimedeanCentralizerChartEquiv C k).val (φ X)).factor = _
  rw [harrisAd_apply]
  change (e : ℂ) / 2 * (1 * (φ X).factor * 1) = _
  rw [one_mul, mul_one]

variable (ρ : Representation ℂ (D.archimedeanCentralizer C) V)

set_option maxHeartbeats 1800000 in
/-- The multiplier twist transports the Harish-Chandra module axioms. -/
theorem isGKModule_clozelMultiplierTwist (e : ℕ) (h : (P).IsGKModule ρ π) :
    (P).IsGKModule (Langlands.twist (χK e).toMonoidHom ρ)
      (D.clozelMultiplierLieTwist C π e) := by
  refine ⟨fun v => ?_, fun v ℓ => ?_, fun c X hc v ℓ => ?_, fun k X v => ?_⟩
  · have : Module.Finite ℂ (orbitSpan ρ v) := h.1 v
    apply Submodule.finiteDimensional_of_le (S₂ := orbitSpan ρ v)
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact (orbitSpan ρ v).smul_mem _ (action_mem_orbitSpan ρ k v)
  · have hc : Continuous (fun k : K => (χK e k : ℂ)) :=
      Units.continuous_val.comp (χK e).continuous
    convert hc.mul (h.2.1 v ℓ) using 1
    funext k
    change ℓ ((χK e k : ℂ) • ρ k v) = _
    rw [map_smul, smul_eq_mul, Pi.mul_apply]
  · have hρ := h.2.2.1 c X hc v ℓ
    obtain ⟨hc₀, Y, rfl, hcY⟩ := hc
    have hc₀' : (c 0).val = (1 : D.rationalInvolution.Points ℝ) := by rw [hc₀]; rfl
    have hχ := hasDerivAt_mul_of_tangent (C := C) (D.isSmoothReal_clozelMultiplierNormOnPoints e)
      1 hc₀' Y hcY
    have hdval : D.rightDerivative C Y (fun g => (χ e (g, 1) : ℂ)) 1 =
        dχ e ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
      change deriv (fun t : ℝ => (χ e (1 * D.pointsExp C (t • Y), 1) : ℂ)) 0 = _
      simpa only [one_mul] using (D.hasDerivAt_clozelMultiplierNormOnPoints_exp C e Y).deriv
    rw [hdval] at hχ
    simp only [one_mul] at hχ
    have hχ' : HasDerivAt (fun t : ℝ => (χK e (c t) : ℂ))
        (dχ e ((1 : ℂ) ⊗ₜ[ℝ] Y)) 0 := hχ
    have hp := hχ'.mul hρ
    have hχ₀ : (χK e (c 0) : ℂ) = 1 := by rw [hc₀, _root_.map_one, Units.val_one]
    have hρ₀ : ρ (c 0) v = v := by rw [hc₀, _root_.map_one]; rfl
    simp only [hχ₀, hρ₀, one_mul] at hp
    convert hp using 1
    · funext t
      change ℓ ((χK e (c t) : ℂ) • ρ (c t) v) = _
      rw [map_smul, smul_eq_mul, Pi.mul_apply]
    · rw [D.clozelMultiplierLieTwist_apply C, map_add, map_smul, smul_eq_mul, add_comm]
  · change (χK e k : ℂ) • ρ k (D.clozelMultiplierLieTwist C π e X v) =
      D.clozelMultiplierLieTwist C π e ((P).ad k X) ((χK e k : ℂ) • ρ k v)
    rw [D.clozelMultiplierLieTwist_apply C, D.clozelMultiplierLieTwist_apply C,
      D.multiplierLieCharacter_ad C, map_add, map_smul, map_smul, smul_add, h.2.2.2]
    rw [smul_comm (χK e k : ℂ) (dχ e X)]

set_option maxHeartbeats 1050000 in
/-- A subspace invariant under a character-twisted pair is invariant under the
original pair because the compact scalars are invertible and the Lie shift
is scalar. -/
theorem isIrreducibleGKModule_clozelMultiplierTwist (e : ℕ)
    (h : IsIrreducibleGKModule ρ π) :
    IsIrreducibleGKModule (Langlands.twist (χK e).toMonoidHom ρ)
      (D.clozelMultiplierLieTwist C π e) := by
  refine ⟨h.1, fun W hK hL => h.2 W ?_ ?_⟩
  · intro k v hv
    have hmem : (χK e k : ℂ) • ρ k v ∈ W := hK k v hv
    have h' := W.smul_mem ((χK e k : ℂ)⁻¹) hmem
    rwa [inv_smul_smul₀ (χK e k).ne_zero] at h'
  · intro X v hv
    have hmem := hL X v hv
    rw [D.clozelMultiplierLieTwist_apply C] at hmem
    exact (Submodule.add_mem_iff_left W (W.smul_mem _ hv)).mp hmem

set_option maxHeartbeats 1350000 in
/-- Intertwiners into the twisted compact action are intertwiners from the
inverse-twisted matrix type into the original action. -/
theorem isAdmissibleGKModule_clozelMultiplierTwist (e : ℕ)
    (h : IsAdmissibleGKModule ρ) :
    IsAdmissibleGKModule (Langlands.twist (χK e).toMonoidHom ρ) := by
  intro d σ hσ
  let ψ := χK e
  let σ' : K →* Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun k => ((ψ k : ℂ)⁻¹) • σ k
      map_one' := by simp
      map_mul' := by
        intro k g
        simp only [_root_.map_mul, Units.val_mul, mul_inv_rev, smul_mul_smul_comm]
        rw [mul_comm ((ψ g : ℂ)⁻¹)] }
  have hi : Continuous (fun k : K => (((ψ k : ℂˣ)⁻¹ : ℂˣ) : ℂ)) :=
    (Units.continuous_val.comp continuous_inv).comp ψ.continuous
  have hc : Continuous σ' := by
    change Continuous (fun k => (ψ k : ℂ)⁻¹ • σ k)
    have hcont := hi.smul hσ
    change Continuous (fun k : K => (((ψ k : ℂˣ)⁻¹ : ℂˣ) : ℂ) • σ k) at hcont
    simpa only [Units.val_inv_eq_inv_val] using hcont
  have he : gkIntertwiners (Langlands.twist ψ.toMonoidHom ρ) d σ = gkIntertwiners ρ d σ' := by
    ext b
    change (∀ k x, b (σ k *ᵥ x) = (ψ k : ℂ) • ρ k (b x)) ↔
      ∀ k x, b (((ψ k : ℂ)⁻¹ • σ k) *ᵥ x) = ρ k (b x)
    constructor
    · intro hb k x
      rw [Matrix.smul_mulVec, map_smul, hb, inv_smul_smul₀ (ψ k).ne_zero]
    · intro hb k x
      have hx := hb k x
      rw [Matrix.smul_mulVec, map_smul] at hx
      rw [← hx, smul_inv_smul₀ (ψ k).ne_zero]
  rw [he]
  exact h d σ' hc

end Langlands.Shimura.CentralSimpleUnitaryData
