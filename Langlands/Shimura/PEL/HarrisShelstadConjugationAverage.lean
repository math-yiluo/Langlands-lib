import Langlands.Analysis.SmoothCompactExtension
import Langlands.Shimura.PEL.HarrisKottwitzCompactConvolution

/-! # Smooth conjugation averages on the Harris norm-one section -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe w

variable {A : Type w} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)
  [Module.Finite ℚ A]

local notation "B" => (ℝ ⊗[ℚ] A)
local notation "G₁" => ↥(normOne σ)

local instance instConjugationAverageTopology : TopologicalSpace B := moduleTopology ℝ B
local instance instConjugationAverageTopologicalRing : IsTopologicalRing B :=
  IsModuleTopology.isTopologicalRing ℝ B

/-- A smooth compactly supported function on the norm-one section is, in any finite real
linear coordinates of the real algebra, the restriction of one smooth compactly supported
ambient function. -/
def NormOneSmoothCompactExtensionStatement : Prop :=
  ∀ (f : G₁ → ℂ), IsSmoothOnNormOne σ f → HasCompactSupport f →
  ∀ (d : ℕ) (c : B ≃ₗ[ℝ] (Fin d → ℝ)),
    ∃ φ : (Fin d → ℝ) → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∀ g : G₁, φ (c g.val.realElement) = f g

omit [Module.Finite ℚ A] in
theorem normOneSmoothCompactExtension : NormOneSmoothCompactExtensionStatement σ := by
  intro f hf hc d c
  exact Langlands.Analysis.smoothCompactExtension (fun g : G₁ => c g.val.realElement) f
    ((continuous_realPoint_coordinates σ c).comp continuous_subtype_val) hc
    (fun g _ => hf d c g)

/-- Averaging the conjugates of a smooth compactly supported function on the norm-one section
against a continuous compactly supported real weight gives a smooth function. -/
def ConjugationAverageSmoothStatement : Prop :=
  have := ‹Module.Finite ℚ A›;
  ∀ (μ : Measure G₁) [IsFiniteMeasureOnCompacts μ] (b : G₁ → ℝ), Continuous b →
    HasCompactSupport b →
  ∀ f : G₁ → ℂ, IsSmoothOnNormOne σ f → HasCompactSupport f →
    IsSmoothOnNormOne σ (fun y => ∫ g, b g • f (g⁻¹ * y * g) ∂μ)

/-- In coordinates, conjugation by a varying point is a continuous family of linear maps,
so the average is a compact linear-parameter integral of a smooth ambient extension. -/
theorem conjugationAverageSmooth : ConjugationAverageSmoothStatement σ := by
  intro μ _ b hb hbc f hf hc d c y₀
  let : T2Space G₁ := t2Space_normOne σ
  obtain ⟨φ, hφ, -, hφf⟩ := normOneSmoothCompactExtension σ f hf hc d c
  let z (g : G₁) : B := g.val.realElement
  have hz : Continuous z := by
    have h : Continuous fun g : G₁ => c.symm (c g.val.realElement) :=
      (IsModuleTopology.continuous_of_linearMap c.symm.toLinearMap).comp
        ((continuous_realPoint_coordinates σ c).comp continuous_subtype_val)
    exact h.congr fun g => c.symm_apply_apply _
  have hx : Continuous fun g : G₁ => z g⁻¹ := hz.comp continuous_inv
  let L (g : G₁) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
    ((c.toLinearMap.comp ((LinearMap.mulLeft ℝ (z g⁻¹)).comp (LinearMap.mulRight ℝ (z g)))).comp
      c.symm.toLinearMap).toContinuousLinearMap
  have hLval (g : G₁) (v : Fin d → ℝ) : L g v = c (z g⁻¹ * (c.symm v * z g)) := rfl
  have hL : Continuous L := continuous_clm_apply.mpr fun v => by
    simp only [hLval]
    exact (IsModuleTopology.continuous_of_linearMap c.toLinearMap).comp
      (hx.mul (continuous_const.mul hz))
  have hconj (g y : G₁) : f (g⁻¹ * y * g) = φ (L g (c y.val.realElement)) := by
    rw [← hφf, hLval, c.symm_apply_apply]
    simp only [z, Subgroup.coe_mul, AlgebraInvolution.Points.realElement_mul, mul_assoc]
  refine ⟨univ, fun v => ∫ g in tsupport b, (b g : ℂ) * φ (L g v) ∂μ, isOpen_univ,
    mem_univ _, ?_, ?_⟩
  · exact (Langlands.Analysis.compactLinearParameterIntegral G₁ (Fin d → ℝ) (Fin d → ℝ) μ
      (tsupport b) hbc univ isOpen_univ univ isOpen_univ (fun g => (b g : ℂ))
      (Complex.continuous_ofReal.comp hb) L hL φ hφ.contDiffOn
      (fun _ _ _ _ => mem_univ _)).1
  · intro y _
    show (∫ g, b g • f (g⁻¹ * y * g) ∂μ) =
      ∫ g in tsupport b, (b g : ℂ) * φ (L g (c y.val.realElement)) ∂μ
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      change b g • f (g⁻¹ * y * g) = (b g : ℂ) * φ (L g (c y.val.realElement))
      rw [hconj, Complex.real_smul]
    · intro g hg
      rw [image_eq_zero_of_notMem_tsupport hg, Complex.ofReal_zero, zero_mul]

end Langlands.Shimura.KottwitzReal
