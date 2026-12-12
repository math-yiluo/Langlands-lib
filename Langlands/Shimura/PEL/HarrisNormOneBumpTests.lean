import Langlands.Analysis.CompactFiberBumpSeparation
import Langlands.Shimura.PEL.HarrisKottwitzSmoothExtension
import Langlands.Shimura.PEL.HarrisNonEllipticDeformation
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Langlands.Shimura.PEL.HarrisRegularCharacterLocalization

/-! # Local smooth tests on the Harris norm-one group -/

noncomputable section

open Algebra NumberField MeasureTheory Metric Set
open scoped Classical ContDiff TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)

open scoped Matrix.Norms.Elementwise

/-- A real smooth compactly supported function of the matrix entries restricts to a
smooth test on the slice and extends with the prescribed split-centre covariance. -/
def TestFunction.ofNormOneMatrixBump
    (χ : Subgroup.center G →* ℂˣ)
    (hχ : Continuous fun r : ℝˣ => (χ (scalarCentral σ r) : ℂ))
    (β : M → ℝ) (hβ : ContDiff ℝ ∞ β) (hβc : HasCompactSupport β) :
    TestFunction σ χ := by
  let : Module.Finite ℚ A := D.finite_rat
  let i : Fin n := ⟨0, Nat.zero_lt_of_lt D.rank_gt_one⟩
  let ℓ : (ℝ ⊗[ℚ] A) →ₗ[ℝ] ℝ :=
    { toFun := fun x => (D.realMatrixEquiv C x C.distinguished i i).re
      map_add' := fun x y => by
        simp only [map_add, Pi.add_apply, Matrix.add_apply, Complex.add_re]
      map_smul' := fun r x => by
        simp only [map_smul, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply,
          Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, smul_eq_mul] }
  have hℓ : ℓ 1 = 1 := by
    change (D.realMatrixEquiv C 1 C.distinguished i i).re = 1
    rw [map_one, Pi.one_apply, Matrix.one_apply_eq, Complex.one_re]
  let f : G₁ → ℂ := fun g => (β (pointMatrices D C g.val) : ℂ)
  have hf : IsSmoothOnNormOne σ f := by
    intro d b g₀
    let L : (Fin d → ℝ) →L[ℝ] M :=
      ((D.realMatrixEquiv C).toLinearMap.comp b.symm.toLinearMap).toContinuousLinearMap
    refine ⟨univ, fun x => (β (L x) : ℂ), isOpen_univ, mem_univ _, ?_, ?_⟩
    · exact (Complex.ofRealCLM.contDiff.comp (hβ.comp L.contDiff)).contDiffOn
    · intro g _
      change (β (D.realMatrixEquiv C g.val.realElement) : ℂ) =
        (β (D.realMatrixEquiv C (b.symm (b g.val.realElement))) : ℂ)
      rw [b.symm_apply_apply]
  have hfc : HasCompactSupport f :=
    (hβc.comp_isClosedEmbedding (isClosedEmbedding_pointMatrices_normOne D C)).comp_left
      Complex.ofReal_zero
  exact TestFunction.ofNormOne σ ℓ hℓ χ hχ f hf hfc

@[simp] theorem TestFunction.ofNormOneMatrixBump_apply
    (χ : Subgroup.center G →* ℂˣ)
    (hχ : Continuous fun r : ℝˣ => (χ (scalarCentral σ r) : ℂ))
    (β : M → ℝ) (hβ : ContDiff ℝ ∞ β) (hβc : HasCompactSupport β) (g : G₁) :
    (TestFunction.ofNormOneMatrixBump D C χ hχ β hβ hβc).toFun g.val =
      (β (pointMatrices D C g.val) : ℂ) := by
  exact extendFromNormOne_apply σ χ (fun x => (β (pointMatrices D C x.val) : ℂ)) g

include C in
/-- A complex-valued function continuous on an open part of the norm-one group vanishes
there if it pairs to zero with every Harris test supported on that part of the slice. -/
theorem eqOn_zero_of_integral_normOneTest_eq_zero
    (χ : Subgroup.center G →* ℂˣ)
    (hχ : Continuous fun r : ℝˣ => (χ (scalarCentral σ r) : ℂ))
    (μ : Measure G₁) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {V : Set G₁} (hV : IsOpen V) {F₀ : G₁ → ℂ} (hF : ContinuousOn F₀ V)
    (hint : ∀ f : TestFunction σ χ, tsupport (fun g : G₁ => f.toFun g.val) ⊆ V →
      ∫ g : G₁, f.toFun g.val * F₀ g ∂μ = 0) :
    EqOn F₀ 0 V := by
  intro g₀ hg₀
  let p : G₁ → M := fun g => pointMatrices D C g.val
  let : HasContDiffBump M := inferInstance
  have hp : Topology.IsClosedEmbedding p := isClosedEmbedding_pointMatrices_normOne D C
  let : T2Space G₁ := hp.isEmbedding.t2Space
  let U : Set M := (p '' Vᶜ)ᶜ
  have hU : IsOpen U := (hp.isClosedMap _ hV.isClosed_compl).isOpen_compl
  have hUV : p ⁻¹' U = V := by
    change p ⁻¹' (p '' Vᶜ)ᶜ = V
    rw [preimage_compl, preimage_image_eq _ hp.isEmbedding.injective, compl_compl]
  have hp₀ : p g₀ ∈ U := by
    change g₀ ∈ p ⁻¹' U
    rwa [hUV]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU (p g₀) hp₀
  let η : ContDiffBump (p g₀) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hηU : tsupport η.toFun ⊆ U := by
    have he : tsupport η.toFun = closedBall (p g₀) (r / 2) := η.tsupport_eq
    exact he.subset.trans ((closedBall_subset_ball (half_lt_self hr)).trans hball)
  have hη₀ : η (p g₀) = 1 := η.one_of_mem_closedBall (mem_closedBall_self η.rIn_pos.le)
  let ηp : G₁ → ℂ := fun g => (η (p g) : ℂ)
  have hηp : tsupport ηp ⊆ V := by
    rw [← hUV]
    exact (tsupport_comp_subset Complex.ofReal_zero (η ∘ p)).trans
      ((tsupport_comp_subset_preimage η hp.continuous).trans (preimage_mono hηU))
  let W : G₁ → ℂ := fun g => ηp g * F₀ g
  have hW : Continuous W := ContinuousOn.continuous_of_tsupport_subset
    ((Complex.continuous_ofReal.comp (η.continuous.comp hp.continuous)).continuousOn.mul hF)
    hV (tsupport_mul_subset_left.trans hηp)
  have hzero := Langlands.Analysis.eq_zero_of_integral_smoothBump_eq_zero μ hp.continuous
    hU hp₀ (fun _ hK _ => hp.isCompact_preimage hK) hW
    (fun g hg => congrArg W (hp.isEmbedding.injective hg)) (by
      intro β hβ hβc hβU
      let γ : M → ℝ := fun m => β m * η m
      have hγ : ContDiff ℝ ∞ γ := hβ.mul (η.contDiff (n := ⊤))
      have hγc : HasCompactSupport γ := hβc.mul_right
      let f := TestFunction.ofNormOneMatrixBump D C χ hχ γ hγ hγc
      have hf : (fun g : G₁ => f.toFun g.val) = fun g => (γ (p g) : ℂ) :=
        funext (TestFunction.ofNormOneMatrixBump_apply D C χ hχ γ hγ hγc)
      have hfV : tsupport (fun g : G₁ => f.toFun g.val) ⊆ V := by
        rw [hf, ← hUV]
        exact (tsupport_comp_subset Complex.ofReal_zero (γ ∘ p)).trans
          ((tsupport_comp_subset_preimage γ hp.continuous).trans
            (preimage_mono (tsupport_mul_subset_left.trans hβU)))
      have he := hint f hfV
      simp_rw [show ∀ g : G₁, f.toFun g.val = (γ (p g) : ℂ) from congrFun hf] at he
      simpa only [W, ηp, γ, Complex.ofReal_mul, mul_assoc] using he)
  simpa only [W, ηp, hη₀, Complex.ofReal_one, one_mul, Pi.zero_apply] using hzero

/-- Local uniqueness of densities tested by smooth Harris functions on the norm-one group. -/
def HarrisNormOneTestSeparationStatement : Prop :=
  have := ‹IsScalarTower E F A›;
  ∀ (χ : Subgroup.center G →* ℂˣ)
    (_ : Continuous fun r : ℝˣ => (χ (scalarCentral σ r) : ℂ))
    (μ : Measure G₁) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {V : Set G₁}, IsOpen V → ∀ {F₀ : G₁ → ℂ}, ContinuousOn F₀ V →
      (∀ f : TestFunction σ χ, tsupport (fun g : G₁ => f.toFun g.val) ⊆ V →
        ∫ g : G₁, f.toFun g.val * F₀ g ∂μ = 0) →
      EqOn F₀ 0 V

include C in
theorem harrisNormOneTestSeparation : HarrisNormOneTestSeparationStatement D := by
  intro χ hχ μ _ _ V hV F₀ hF hint
  exact eqOn_zero_of_integral_normOneTest_eq_zero D C χ hχ μ hV hF hint

end Langlands.Shimura.KottwitzReal
