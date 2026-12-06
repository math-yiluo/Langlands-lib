import Langlands.Analysis.Local.QuotientNormalizingProduct
import Langlands.HarmonicAnalysis.Distribution.Haar
import Langlands.HarmonicAnalysis.Distribution.TensorProduct
import Mathlib.MeasureTheory.Integral.Prod

/-! # Orbital integrals under averaging along principal fibers -/

noncomputable section

namespace Langlands.HarmonicAnalysis.SchwartzBruhat

open MeasureTheory MeasureTheory.Measure QuotientIntegration Set _root_.Topology
open scoped ENNReal

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Y : Type w} [TopologicalSpace Y] [T2Space Y]
  {S : Subgroup G} [MeasurableSpace S] [BorelSpace S]
  {T : Subgroup H} [MeasurableSpace T] [BorelSpace T]
  [MeasurableSpace (LeftQuotient S)] [BorelSpace (LeftQuotient S)]
  [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]
  {μG : Measure G} [IsFiniteMeasureOnCompacts μG] [μG.IsMulLeftInvariant] [μG.IsInvInvariant]
  {μH : Measure H} [IsFiniteMeasureOnCompacts μH]
  {μS : Measure S} [μS.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μS]
  {μT : Measure T} [μT.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μT]
  {νG : Measure (LeftQuotient S)} {νH : Measure (LeftQuotient T)}

/-- Principal fiber integration restricted to the preimage of a measurable set in
the slice quotient corresponds to first-coordinate integration over that set. -/
theorem principalOrbitIntegral_restrict_eq (j : H →* G) (hj : Continuous j)
    (hS : IsClosed (S : Set G)) (hT : IsClosed (T : Set H))
    (hνG : IsCompatible S μG μS νG) (hνH : IsCompatible T μH μT νH)
    (hMeasure : μS.map Subtype.val = μT.map (fun t : T => j t.val))
    {ρ : G → ℝ≥0∞} (hρ : IsNormalizingFunction S μS ρ)
    (ξ : LeftQuotient T → Y) (hconv : ∀ b : SchwartzBruhat Y, Integrable (fun y => b (ξ y)) νH)
    {C : Set (LeftQuotient T)} (hC : MeasurableSet C)
    (a : SchwartzBruhat (G × Y)) (f : LeftQuotient S → ℂ) (hf : Measurable f)
    (hFiber : ∀ g : G, f (leftQuotientMap S g) =
      ∫ h in leftQuotientMap T ⁻¹' C, a (g⁻¹ * j h, ξ (leftQuotientMap T h)) ∂μH) :
    Integrable f νG ∧ (∫ x, f x ∂νG) =
      ∫ y in C, Distribution.partialApplyFst (Distribution.ofMeasure μG) a (ξ y) ∂νH := by
  let : νH.Regular := hνH.regular
  let : LocallyCompactSpace (LeftQuotient T) := leftQuotient_locallyCompactSpace T
  let : SecondCountableTopology (LeftQuotient T) :=
    (leftQuotient_isOpenQuotientMap T).secondCountableTopology
  let m := μG.withDensity ρ
  let F₀ : G × LeftQuotient T → ℂ := fun z => a (z.1, ξ z.2)
  have hF₀ : Integrable F₀ (μG.prod νH) := by
    obtain ⟨n, p, q, ha⟩ := SchwartzBruhat.exists_tensor_expansion a
    have he : F₀ = fun z => ∑ i : Fin n, p i z.1 * q i (ξ z.2) :=
      funext fun z => ha z.1 (ξ z.2)
    rw [he]
    exact integrable_finsetSum _ fun i _ => (Distribution.test_integrable μG (p i)).mul_prod (hconv (q i))
  let F := (Prod.snd ⁻¹' C).indicator F₀
  have hF : Integrable F (μG.prod νH) :=
    hF₀.integrableOn.integrable_indicator (measurable_snd hC)
  let φ : G × H → G × LeftQuotient T := fun z => (z.1⁻¹ * j z.2, leftQuotientMap T z.2)
  have hφ : MeasurePreserving φ (m.prod μH) (μG.prod νH) :=
    ⟨(continuous_fst.inv.mul (hj.comp continuous_snd)).measurable.prodMk
      (continuous_quotient_mk'.measurable.comp measurable_snd),
      map_normalizing_prod_leftQuotient j hj hT hνH hMeasure hρ⟩
  have hφF : Integrable (F ∘ φ) (m.prod μH) := hφ.integrable_comp_of_integrable hF
  have hqS : MeasurePreserving (leftQuotientMap S) m νG :=
    ⟨continuous_quotient_mk'.measurable, (hνG.eq_map_withDensity hS hρ).symm⟩
  have hfEq : f ∘ leftQuotientMap S = fun g => ∫ h, (F ∘ φ) (g, h) ∂μH := by
    have hpre : MeasurableSet (leftQuotientMap T ⁻¹' C) := continuous_quotient_mk'.measurable hC
    funext g
    rw [Function.comp_apply, hFiber, ← integral_indicator hpre]
    congr 1
  refine ⟨(hqS.integrable_comp hf.aestronglyMeasurable).mp (hfEq.symm ▸ hφF.integral_prod_left), ?_⟩
  calc
    _ = ∫ g, (f ∘ leftQuotientMap S) g ∂m := by
      rw [← hqS.map_eq, integral_map hqS.measurable.aemeasurable hf.aestronglyMeasurable]
      rfl
    _ = ∫ z, (F ∘ φ) z ∂m.prod μH := by rw [hfEq, integral_prod _ hφF]
    _ = ∫ z, F z ∂μG.prod νH := by
      rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable (hφ.map_eq.symm ▸ hF.aestronglyMeasurable)]
      rfl
    _ = ∫ y in C, Distribution.partialApplyFst (Distribution.ofMeasure μG) a (ξ y) ∂νH := by
      rw [integral_prod_symm F hF, ← integral_indicator hC]
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y ∈ C
      · simp [F, F₀, hy, Distribution.ofMeasure_apply]
      · simp [F, hy]

/-- The product normalizing identity transports absolute convergence and the value of the
orbital integral from integration in the first coordinate of a product test to a test
obtained by integrating along the principal fibers. -/
theorem principalOrbitIntegral_eq (j : H →* G) (hj : Continuous j)
    (hS : IsClosed (S : Set G)) (hT : IsClosed (T : Set H))
    (hνG : IsCompatible S μG μS νG) (hνH : IsCompatible T μH μT νH)
    (hMeasure : μS.map Subtype.val = μT.map (fun t : T => j t.val))
    {ρ : G → ℝ≥0∞} (hρ : IsNormalizingFunction S μS ρ)
    (ξ : LeftQuotient T → Y) (hconv : ∀ b : SchwartzBruhat Y, Integrable (fun y => b (ξ y)) νH)
    (a : SchwartzBruhat (G × Y)) (f : LeftQuotient S → ℂ) (hf : Measurable f)
    (hFiber : ∀ g : G, f (leftQuotientMap S g) =
      ∫ h, a (g⁻¹ * j h, ξ (leftQuotientMap T h)) ∂μH) :
    Integrable f νG ∧ (∫ x, f x ∂νG) =
      ∫ y, Distribution.partialApplyFst (Distribution.ofMeasure μG) a (ξ y) ∂νH := by
  simpa only [preimage_univ, Measure.restrict_univ] using
    principalOrbitIntegral_restrict_eq j hj hS hT hνG hνH hMeasure hρ ξ hconv
      MeasurableSet.univ a f hf (fun g => by simpa only [preimage_univ, Measure.restrict_univ] using hFiber g)

/-- Orbital integration of principal fiber averages at independent universes. -/
def PrincipalOrbitIntegralStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (H : Type v) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (Y : Type w) [TopologicalSpace Y] [T2Space Y]
    (S : Subgroup G) [MeasurableSpace S] [BorelSpace S]
    (T : Subgroup H) [MeasurableSpace T] [BorelSpace T]
    [MeasurableSpace (LeftQuotient S)] [BorelSpace (LeftQuotient S)]
    [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]
    (μG : Measure G) [IsFiniteMeasureOnCompacts μG] [μG.IsMulLeftInvariant] [μG.IsInvInvariant]
    (μH : Measure H) [IsFiniteMeasureOnCompacts μH]
    (μS : Measure S) [μS.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μS]
    (μT : Measure T) [μT.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μT]
    (νG : Measure (LeftQuotient S)) (νH : Measure (LeftQuotient T)),
    ∀ (j : H →* G), Continuous j → IsClosed (S : Set G) → IsClosed (T : Set H) →
    IsCompatible S μG μS νG → IsCompatible T μH μT νH →
    μS.map Subtype.val = μT.map (fun t : T => j t.val) →
    ∀ (ρ : G → ℝ≥0∞), IsNormalizingFunction S μS ρ →
    ∀ (ξ : LeftQuotient T → Y), (∀ b : SchwartzBruhat Y, Integrable (fun y => b (ξ y)) νH) →
    ∀ (a : SchwartzBruhat (G × Y)) (f : LeftQuotient S → ℂ), Measurable f →
    (∀ g : G, f (leftQuotientMap S g) = ∫ h, a (g⁻¹ * j h, ξ (leftQuotientMap T h)) ∂μH) →
      Integrable f νG ∧ (∫ x, f x ∂νG) = ∫ y, Distribution.partialApplyFst (Distribution.ofMeasure μG) a (ξ y) ∂νH

theorem principalOrbitIntegral : PrincipalOrbitIntegralStatement.{u, v, w} := by
  intro G _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ Y _ _ S _ _ T _ _ _ _ _ _ μG _ _ _ μH _ μS _ _ μT _ _
    νG νH j hj hS hT hνG hνH hm ρ hρ ξ hconv a f hf hFiber
  exact principalOrbitIntegral_eq j hj hS hT hνG hνH hm hρ ξ hconv a f hf hFiber

end Langlands.HarmonicAnalysis.SchwartzBruhat
