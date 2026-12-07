import Langlands.Global.LeftCosetUnfoldingBound
import Langlands.Global.LeftCosetHaarMeasure

/-! # Tonelli and right translation on a discrete quotient

For a discrete subgroup `Γ` of a locally compact group `H` and its Haar quotient measure,
integrals over `Γ \ H` of a left `Γ`-invariant function, evaluated at representatives, may be
interchanged with integrals over an auxiliary measure space, and right translations preserve
them when the quotient measure is right invariant. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Langlands.Global.LeftCosetSpace

universe u

variable {H : Type u} [Group H] (Γ : Subgroup H) [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- **Tonelli on a discrete quotient.** Let `G : H → K → [0, ∞]` be jointly measurable and left
`Γ`-invariant in the first variable. Then the iterated integrals of `(q, κ) ↦ G(q.out, κ)` over
the discrete quotient measure and an s-finite measure on `K` agree in both orders. -/
theorem lintegral_comp_out_lintegral_swap (hΓ : IsDiscrete (Γ : Set H)) (ν : Measure H)
    [SFinite ν] {K : Type*} [MeasurableSpace K] (μ : Measure K) [SFinite μ]
    {G : H → K → ℝ≥0∞} (hG : Measurable (Function.uncurry G))
    (hinv : ∀ γ ∈ Γ, ∀ (g : H) (κ : K), G (γ * g) κ = G g κ) :
    ∫⁻ y, ∫⁻ κ, G y.out κ ∂μ ∂(discreteQuotientMeasure Γ hΓ ν) =
      ∫⁻ κ, ∫⁻ y, G y.out κ ∂(discreteQuotientMeasure Γ hΓ ν) ∂μ := by
  set D := fundamentalDomain Γ hΓ
  have hf : Measurable fun g => ∫⁻ κ, G g κ ∂μ := hG.lintegral_prod_right'
  have hfinv : ∀ γ ∈ Γ, ∀ g : H, (∫⁻ κ, G (γ * g) κ ∂μ) = ∫⁻ κ, G g κ ∂μ :=
    fun γ hγ g => lintegral_congr fun κ => hinv γ hγ g κ
  have hGκ (κ : K) : Measurable fun g => G g κ := hG.comp (measurable_id.prodMk measurable_const)
  unfold discreteQuotientMeasure quotientMeasure
  rw [lintegral_map (measurable_comp_out Γ hf hfinv) (measurable_mk Γ)]
  simp_rw [apply_out_mk Γ (f := fun g => ∫⁻ κ, G g κ ∂μ) hfinv]
  rw [lintegral_lintegral_swap hG.aemeasurable]
  refine lintegral_congr fun κ => ?_
  rw [lintegral_map (measurable_comp_out Γ (hGκ κ) fun γ hγ g => hinv γ hγ g κ)
    (measurable_mk Γ)]
  simp_rw [apply_out_mk Γ (f := fun g => G g κ) fun γ hγ g => hinv γ hγ g κ]

omit [TopologicalSpace H] [IsTopologicalGroup H] [BorelSpace H] [SecondCountableTopology H] in
/-- **Right translation on a discrete quotient.** If right translation by `g` preserves the
quotient measure, the integral of a left `Γ`-invariant measurable function at representatives is
unchanged when the representatives are multiplied on the right by `g`. -/
theorem lintegral_comp_out_mul_right {ν : Measure (LeftCosetSpace Γ)} (g : H)
    (hg : MeasurePreserving (rightTranslate Γ g) ν ν) {f : H → ℝ≥0∞} (hf : Measurable f)
    (hinv : ∀ γ ∈ Γ, ∀ x : H, f (γ * x) = f x) :
    ∫⁻ y, f (y.out * g) ∂ν = ∫⁻ y, f y.out ∂ν := by
  have hfg : ∀ y : LeftCosetSpace Γ, f (y.out * g) = f (rightTranslate Γ g y).out := by
    intro y
    obtain ⟨γ, hγ, he⟩ := exists_out_mk_eq_mul Γ (y.out * g)
    have hy : rightTranslate Γ g y = mk Γ (y.out * g) := by
      conv_lhs => rw [← Quotient.out_eq y]
      exact rightTranslate_mk Γ g y.out
    rw [hy, he, hinv γ hγ]
  simp_rw [hfg]
  exact hg.lintegral_comp (measurable_comp_out Γ hf hinv)

end Langlands.Global.LeftCosetSpace
