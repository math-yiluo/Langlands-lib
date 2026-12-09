import Langlands.HarmonicAnalysis.SmoothWeakIntegral
import Langlands.Representation.Hecke.ActionIntegrand
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Compact averaging of tests for a weak integral

A scalar test on the inducing carrier need not be smooth. Under compact
equivariance its integral can still be recovered from a smooth test, if the
scalar integrand is integrable.
-/

noncomputable section

namespace Langlands.HarmonicAnalysis.SmoothWeakIntegral

open MeasureTheory Filter

variable {G X V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
  [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
  {μ : Measure X} [SFinite μ] {f : X → V} {v : V}

/-- For a locally constant equivariant integrand, compact averaging recovers
the integral against an algebraic functional from its smooth averaged test. -/
theorem HasIntegral.apply_of_compact_equivariance
    (hw : HasIntegral ρ μ f v) (hρ : IsSmooth ρ) (hf : IsLocallyConstant f)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    (ν : Measure K) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant]
    (act : K → X ≃ᵐ X) (hact : ∀ k, MeasurePreserving (act k) μ μ)
    (hcov : ∀ k : K, ∀ x, ρ (k : G) (f x) = f (act k x))
    (hv : ∀ k : K, ρ (k : G) v = v)
    (ℓ : Module.Dual ℂ V) (hℓ : MeasureTheory.Integrable (fun x => ℓ (f x)) μ) :
    (∫ x, ℓ (f x) ∂μ) = ℓ v := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : ContinuousMul K := inferInstanceAs (ContinuousMul K.toSubgroup)
  have hloc (z : V) : IsLocallyConstant (fun k : K => ℓ (ρ (k : G) z)) :=
    ((Hecke.orbitMap_locallyConstant ρ (hρ z)).comp_continuous continuous_subtype_val).comp ℓ
  have hint (z : V) : MeasureTheory.Integrable (fun k : K => ℓ (ρ (k : G) z)) ν :=
    (hloc z).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let aℓ : Module.Dual ℂ V :=
    { toFun := fun z => ∫ k : K, ℓ (ρ (k : G) z) ∂ν
      map_add' := by
        intro z z'
        simp only [map_add]
        exact integral_add (hint z) (hint z')
      map_smul' := by
        intro c z
        simp only [map_smul, RingHom.id_apply, integral_smul] }
  let ℓ₀ : SmoothDual ρ := ⟨aℓ, K, fun k => by
    apply LinearMap.ext
    intro z
    change (∫ j : K, ℓ (ρ (j : G) (ρ (k : G)⁻¹ z)) ∂ν) =
      ∫ j : K, ℓ (ρ (j : G) z) ∂ν
    simp_rw [← Module.End.mul_apply, ← map_mul]
    exact integral_mul_right_eq_self (fun j : K => ℓ (ρ (j : G) z)) k⁻¹⟩
  let b : K × X → ℂ := fun z => ℓ (ρ (z.1 : G) (f z.2))
  have hbloc : IsLocallyConstant b := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    have h₁ := ((hloc (f z.2)).comp_continuous continuous_fst).eventually_eq z
    have h₂ := (hf.comp_continuous continuous_snd).eventually_eq z
    filter_upwards [h₁, h₂] with z' hz₁ hz₂
    change f z'.2 = f z.2 at hz₂
    exact (congrArg (fun w => ℓ (ρ (z'.1 : G) w)) hz₂).trans hz₁
  have hbs (k : K) : MeasureTheory.Integrable (fun x => b (k, x)) μ := by
    change MeasureTheory.Integrable (fun x => ℓ (ρ (k : G) (f x))) μ
    simp_rw [hcov k]
    exact (hact k).integrable_comp_of_integrable hℓ
  have hnorm (k : K) : (∫ x, ‖b (k, x)‖ ∂μ) = ∫ x, ‖ℓ (f x)‖ ∂μ := by
    simpa only [b, hcov] using (hact k).integral_comp' (fun x => ‖ℓ (f x)‖)
  have hbi : MeasureTheory.Integrable b (ν.prod μ) := by
    refine (integrable_prod_iff hbloc.continuous.measurable.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall hbs, ?_⟩
    simpa only [hnorm] using (integrable_const (μ := ν) (∫ x, ‖ℓ (f x)‖ ∂μ))
  have hscalar (k : K) : (∫ x, b (k, x) ∂μ) = ∫ x, ℓ (f x) ∂μ := by
    simpa only [b, hcov] using (hact k).integral_comp' (fun x => ℓ (f x))
  calc
    (∫ x, ℓ (f x) ∂μ) = ∫ k, ∫ x, b (k, x) ∂μ ∂ν := by simp [hscalar]
    _ = ∫ z, b z ∂ν.prod μ := (integral_prod b hbi).symm
    _ = ∫ x, ∫ k, b (k, x) ∂ν ∂μ := integral_prod_symm b hbi
    _ = ∫ x, ℓ₀.val (f x) ∂μ := rfl
    _ = ℓ₀.val v := (hw ℓ₀).2
    _ = ℓ v := by
      change (∫ k : K, ℓ (ρ (k : G) v) ∂ν) = _
      simp [hv]

end Langlands.HarmonicAnalysis.SmoothWeakIntegral
