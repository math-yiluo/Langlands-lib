import Langlands.Stabilization.Ordinary.Spectral.OrbitalComparison
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! # Changing spectral coordinates in orbital densities -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Spectral

open MeasureTheory
open scoped MeasureTheory

variable {S T : Type*} [mS : MeasurableSpace S] [mT : MeasurableSpace T]
  {ν : Measure S} {μ : Measure T}

/-- Push an integrable complex weight down along a measure-preserving map.
One density works for all measurable test functions whose weighted pullbacks
are integrable, including when the map has nontrivial fibres. -/
theorem exists_density_map [IsFiniteMeasure ν] {σ : S → T} (hσ : MeasurePreserving σ ν μ)
    {w : S → ℂ} (hw : Integrable w ν) :
    ∃ ρ : T → ℂ, Integrable ρ μ ∧ ∀ g : T → ℂ, Measurable g →
      Integrable (fun s => w s * g (σ s)) ν →
      Integrable (fun t => ρ t * g t) μ ∧
        (∫ s, w s * g (σ s) ∂ν) = ∫ t, ρ t * g t ∂μ := by
  have hm : mT.comap σ ≤ mS := hσ.measurable.comap_le
  have hcond : StronglyMeasurable[mT.comap σ] (ν[w | mT.comap σ]) := stronglyMeasurable_condExp
  obtain ⟨ρ, hρ, he⟩ := hcond.exists_eq_measurable_comp
  refine ⟨ρ, (hσ.integrable_comp hρ.aestronglyMeasurable).mp ?_, fun g hg hprod => ?_⟩
  · rw [← he]
    exact integrable_condExp
  have hgm : StronglyMeasurable[mT.comap σ] (g ∘ σ) :=
    (hg.comp (comap_measurable σ)).stronglyMeasurable
  have hp : ν[fun s => w s * g (σ s) | mT.comap σ] =ᵐ[ν] (fun t => ρ t * g t) ∘ σ := by
    have hi := condExp_bilin_of_stronglyMeasurable_right (ContinuousLinearMap.mul ℝ ℂ)
      hgm hprod hw
    rw [he] at hi
    exact hi
  refine ⟨(hσ.integrable_comp (hρ.mul hg.stronglyMeasurable).aestronglyMeasurable).mp
    (integrable_condExp.congr hp), ?_⟩
  rw [← integral_condExp (μ := ν) (f := fun s => w s * g (σ s)) hm,
    integral_congr_ae hp, ← hσ.map_eq]
  exact (integral_map hσ.measurable.aemeasurable
    (hρ.mul hg.stronglyMeasurable).aestronglyMeasurable).symm

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {X : Type*}
  {e : T → X} {φ : E → X → ℂ}

/-- The linear forms admitting an integrable density in the given coordinates. -/
def densityForms (μ : Measure T) (e : T → X) (φ : E → X → ℂ) :
    Submodule ℂ (E →ₗ[ℂ] ℂ) where
  carrier := {J | ∃ ρ, Integrable ρ μ ∧ FourierDensity μ e φ J ρ}
  zero_mem' := by
    refine ⟨0, integrable_zero _ _ _, fun f => ?_⟩
    simp
  add_mem' := by
    rintro J K ⟨ρ, hρ, hJ⟩ ⟨τ, hτ, hK⟩
    refine ⟨ρ + τ, hρ.add hτ, fun f => ?_⟩
    simp only [Pi.add_apply, add_mul, LinearMap.add_apply, (hJ f).2, (hK f).2,
      integral_add (hJ f).1 (hK f).1]
    exact ⟨(hJ f).1.add (hK f).1, trivial⟩
  smul_mem' := by
    rintro c J ⟨ρ, hρ, hJ⟩
    refine ⟨fun t => c * ρ t, hρ.const_mul c, fun f => ?_⟩
    simp only [mul_assoc, LinearMap.smul_apply, smul_eq_mul, (hJ f).2, integral_const_mul]
    exact ⟨(hJ f).1.const_mul c, trivial⟩

/-- Finite combinations of orbital integrals, with no global finiteness
requirement on the set of generators. -/
theorem fourierDensity_of_span {A : Set (E →ₗ[ℂ] ℂ)}
    (hA : ∀ J ∈ A, J ∈ densityForms μ e φ) {L : E →ₗ[ℂ] ℂ} (hL : L ∈ Submodule.span ℂ A) :
    ∃ ρ, FourierDensity μ e φ L ρ := by
  obtain ⟨ρ, _, hρ⟩ : L ∈ densityForms μ e φ := Submodule.span_le.mpr hA hL
  exact ⟨ρ, hρ⟩

variable [TopologicalSpace T] [CompactSpace T] [BorelSpace T]

/-- An ordinary Fourier integral whose tests expand in the other coordinates
along finitely many measure-preserving maps has a density in those coordinates.
Integrability of the coefficients is required only after weighting. -/
theorem FourierDensity.reindex [IsFiniteMeasure ν] {Y : Type*} {b : S → Y}
    {ψ : E → Y → ℂ} {J : E →ₗ[ℂ] ℂ} {w : S → ℂ} (hJ : FourierDensity ν b ψ J w)
    (hc : ∀ f, Continuous (fun t => φ f (e t))) {I : Type*} [Fintype I]
    (σ : I → S → T) (a : I → S → ℂ) (hσ : ∀ i, MeasurePreserving (σ i) ν μ)
    (ha : ∀ i, Integrable (fun s => w s * a i s) ν)
    (hψ : ∀ f s, ψ f (b s) = ∑ i, a i s * φ f (e (σ i s))) :
    J ∈ densityForms μ e φ := by
  choose ρ hρ hr using fun i => exists_density_map (hσ i) (ha i)
  refine ⟨fun t => ∑ i, ρ i t, integrable_finsetSum _ (fun i _ => hρ i), fun f => ?_⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hc f).continuousOn
  have hi (i : I) : Integrable (fun s => w s * a i s * φ f (e (σ i s))) ν :=
    (ha i).mul_bdd ((hc f).measurable.comp (hσ i).measurable).aestronglyMeasurable
      (.of_forall fun s => hC (σ i s) (Set.mem_univ _))
  have ht (i : I) := hr i _ (hc f).measurable (hi i)
  simp only [Finset.sum_mul]
  refine ⟨integrable_finsetSum _ (fun i _ => (ht i).1), ?_⟩
  rw [(hJ f).2, integral_finsetSum _ (fun i _ => (ht i).1)]
  simp only [hψ, Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => (ht i).2

end Langlands.Stabilization.Ordinary.Spectral
