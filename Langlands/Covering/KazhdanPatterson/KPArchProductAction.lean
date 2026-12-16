import Langlands.Covering.KazhdanPatterson.KPArchFiniteLevel

/-! # Product actions under a proper surjective homomorphism -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
namespace Langlands.KazhdanPatterson.KPArchRadial
open Langlands.Analysis Langlands.Hecke
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped NNReal

/-- Assembly of the archimedean and finite factors. Properness allows for a shared
compact kernel in the map from the product to the adelic group. -/
structure ProductAssembly (G B E : Type*) [Group G] [Group B] [Group E]
    [TopologicalSpace G] [TopologicalSpace B] [TopologicalSpace E] where
  hom : G × B →* E
  proper : IsProperMap hom
  onto : Function.Surjective hom

namespace ProductAssembly
variable {G B E : Type*} [Group G] [Group B] [Group E]
  [TopologicalSpace G] [TopologicalSpace B] [TopologicalSpace E] (q : ProductAssembly G B E)

/-- Restriction to the archimedean factor. -/
def arch : G →* E := q.hom.comp (MonoidHom.inl G B)

/-- Restriction to the finite factor. -/
def finite : B →* E := q.hom.comp (MonoidHom.inr G B)

theorem continuous_arch : Continuous q.arch :=
  q.proper.continuous.comp (continuous_id.prodMk continuous_const)

theorem continuous_finite : Continuous q.finite :=
  q.proper.continuous.comp (continuous_const.prodMk continuous_id)

theorem mul (g : G) (b : B) : q.finite b * q.arch g = q.hom (g,b) := by
  change q.hom (1,b) * q.hom (g,1) = _
  rw [← map_mul]
  simp

theorem commute (b : B) (g : G) : Commute (q.finite b) (q.arch g) := by
  change q.finite b * q.arch g = q.hom (g,1) * q.hom (1,b)
  rw [q.mul, ← map_mul]
  simp

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [IsTopologicalGroup B] [MeasurableSpace B] [BorelSpace B]
  [SecondCountableTopology B] [LocallyCompactSpace B] [IsTopologicalGroup E]
  [MeasurableSpace E] [BorelSpace E] [T2Space E] [SecondCountableTopology E] [LocallyCompactSpace E]
  (μ : Measure G) (ν : Measure B) (η : Measure E) [IsHaarMeasure μ] [IsHaarMeasure ν]
  [IsHaarMeasure η]

omit [SecondCountableTopology G] [LocallyCompactSpace G] [SecondCountableTopology E] in
theorem haar : IsHaarMeasure ((μ.prod ν).map q.hom) :=
  isHaarMeasure_map (μ.prod ν) q.hom q.proper.continuous q.onto
    (isProperMap_iff_tendsto_cocompact.mp q.proper).2

/-- The pushforward of product Haar is this multiple of the chosen global Haar. -/
def scale : ℝ :=
  let := q.haar μ ν
  haarScalarFactor ((μ.prod ν).map q.hom) η

omit [SecondCountableTopology G] [LocallyCompactSpace G] [SecondCountableTopology E] in
theorem scale_pos : 0 < q.scale μ ν η := by
  let := q.haar μ ν
  exact haarScalarFactor_pos_of_isHaarMeasure ((μ.prod ν).map q.hom) η

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ρ : E →* (H →L[ℂ] H)) (hn : ∀ y x, ‖ρ y x‖ = ‖x‖)
  (hc : ∀ x, Continuous fun y => ρ y x)

include hn hc in
/-- The change of Haar normalization is independent of the tensor, including its
archimedean convolution exponent. -/
theorem product_integral (f : G → ℂ) (hf : Integrable f μ) (g : B → ℂ) (hg : Integrable g ν)
    (k : E → ℂ) (hk : Continuous k) (he : ∀ a b, k (q.hom (a,b)) = f a * g b) (x : H) :
    (∫ b, g b • ρ (q.finite b) (∫ a, f a • ρ (q.arch a) x ∂μ) ∂ν) =
      (q.scale μ ν η : ℂ) • ∫ y, k y • ρ y x ∂η := by
  let := q.haar μ ν
  let I : E → H := fun y => k y • ρ y x
  have hI : Continuous I := hk.smul (hc x)
  have hmap : (∫ p, I (q.hom p) ∂μ.prod ν) = (q.scale μ ν η : ℂ) • ∫ y, I y ∂η := by
    rw [← integral_map q.proper.continuous.measurable.aemeasurable hI.aestronglyMeasurable,
      isMulLeftInvariant_eq_smul ((μ.prod ν).map q.hom) η, integral_smul_nnreal_measure,
      NNReal.smul_def, Complex.coe_smul]
    rfl
  have hi := isometricActionIntegrand_integrable (μ.prod ν) (ρ.comp q.hom)
    (fun p => hn (q.hom p)) (fun v => ((hc v).comp q.proper.continuous).aestronglyMeasurable)
    _ (hf.mul_prod hg) x
  have hi' : Integrable (fun p => I (q.hom p)) (μ.prod ν) := by
    refine hi.congr (Filter.Eventually.of_forall fun p => ?_)
    simp [I, he]
  refine Eq.trans ?_ hmap
  rw [integral_prod_symm _ hi']
  apply integral_congr_ae
  filter_upwards with b
  have hA := isometricActionIntegrand_integrable μ (ρ.comp q.arch)
    (fun a => hn (q.arch a)) (fun v => ((hc v).comp q.continuous_arch).aestronglyMeasurable)
    f hf x
  simp only [MonoidHom.comp_apply] at hA
  rw [← (ρ (q.finite b)).integral_comp_comm hA, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with a
  unfold I
  rw [he, ← q.mul, map_mul, map_smul, smul_smul, mul_comm (g b)]
  rfl

variable [T2Space G] {F : ℕ → G → ℂ} {c : ℝ} (h : IsScaledPowerFamily μ F c)

/-- Product formula as an equality of bounded operators. -/
theorem product_action (j : ℕ) (g : HeckeAlgebra ν) (k : E → ℂ) (hk : Continuous k)
    (he : ∀ a b, k (q.hom (a,b)) = F j a * g b)
    (T : H →L[ℂ] H) (ht : ∀ x, T x = ∫ y, k y • ρ y x ∂η) :
    finiteAction ν (ρ.comp q.finite) (fun b => hn (q.finite b))
      (fun x => ((hc x).comp q.continuous_finite).aestronglyMeasurable) g *
    h.integrated (ρ.comp q.arch) (fun a => hn (q.arch a))
      (fun x => ((hc x).comp q.continuous_arch).aestronglyMeasurable) j =
    (q.scale μ ν η : ℂ) • T := by
  ext1 x
  rw [_root_.smul_apply, ht]
  exact q.product_integral μ ν η ρ hn hc _ (h.integrable j) g
    (HarmonicAnalysis.SchwartzBruhat.integrable (HeckeAlgebra.toTestFunction ν g) ν) k hk he x

end ProductAssembly
end Langlands.KazhdanPatterson.KPArchRadial
