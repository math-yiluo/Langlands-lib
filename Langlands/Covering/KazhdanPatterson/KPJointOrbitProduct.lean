import Langlands.Covering.KazhdanPatterson.KPTraceSplitOrbit
import Langlands.TraceFormula.PiOrbitalProductFormula

/-! # Joint quotient integrals over selected factors -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.KazhdanPatterson
open MeasureTheory MeasureTheory.Measure QuotientIntegration TraceFormula
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
local notation "C" => twistedCentralizer (MonoidHom.id _)

variable {ι : Type} {H : ι → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  [∀ i, IsTopologicalGroup (H i)]

/-- A function of the individual quotient coordinates viewed on the quotient of the product. -/
def kpJointOrbitFunction (z : ∀ i, H i) (f : (∀ i, LeftQuotient (C (z i))) → ℂ) :
    LeftQuotient (C z) → ℂ := f ∘ piCentralizerQuotientHomeomorph z

theorem kpJointOrbitFunction_mk (z : ∀ i, H i) (f : (∀ i, LeftQuotient (C (z i))) → ℂ)
    (g : ∀ i, H i) : kpJointOrbitFunction z f (Quotient.mk _ g) = f (fun i => Quotient.mk _ (g i)) := rfl

variable [Fintype ι] [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)]
    [∀ i, SecondCountableTopology (H i)] [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
    {J G : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
    [LocallyCompactSpace J] [SecondCountableTopology J] [MeasurableSpace J] [BorelSpace J]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]

section Product
variable (D : (∀ i, H i) × J ≃ₜ* G) (δ : G)
local notation "x" => Prod.fst (D.symm δ)
local notation "y" => Prod.snd (D.symm δ)

/-- A single complementary quotient measure works for all joint functions of the selected
quotient coordinates. -/
theorem kpJointOrbitProduct (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (M : Measure (C δ)) [M.IsHaarMeasure] [M.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (C δ))) (hc : IsCompatible (C δ) μ M ν)
    (μi : ∀ i, Measure (H i)) [∀ i, (μi i).IsHaarMeasure] [∀ i, (μi i).IsMulRightInvariant]
    (Mi : ∀ i, Measure (C (x i))) [∀ i, (Mi i).IsHaarMeasure] [∀ i, (Mi i).IsMulRightInvariant]
    (νi : ∀ i, Measure (LeftQuotient (C (x i)))) (hi : ∀ i, IsCompatible (C (x i)) (μi i) (Mi i) (νi i)) :
    ∃ νJ : Measure (LeftQuotient (C y)), ∀ (f : (∀ i, LeftQuotient (C (x i))) → ℂ)
      (φ : LeftQuotient (C y) → ℂ) (F : LeftQuotient (C δ) → ℂ),
      (∀ g, F (Quotient.mk _ g) = f (fun i => Quotient.mk _ ((D.symm g).1 i)) *
        φ (Quotient.mk _ (D.symm g).2)) →
      (∫ q, F q ∂ν) = (∫ q, f q ∂Measure.pi νi) * ∫ q, φ q ∂νJ := by
  obtain ⟨M₁, hm, hr, _, ν₁, hc₁, hp⟩ := exists_compatible_piLeftQuotient
    (fun i => C (x i)) (C x) (mem_twistedCentralizer_pi x)
    (fun i => isClosed_twistedCentralizer (MonoidHom.id _) continuous_id (x i))
    μi Mi (fun _ => inferInstance) (fun _ => inferInstance) νi hi
  have h₁ := isClosed_twistedCentralizer (MonoidHom.id _) continuous_id x
  have h₂ := isClosed_twistedCentralizer (MonoidHom.id _) continuous_id y
  have hG := isClosed_twistedCentralizer (MonoidHom.id _) continuous_id δ
  obtain ⟨νJ, hsplit⟩ := twistedOrbitalIntegral_product_of_prescribedHaar D
    (MonoidHom.id _) (MonoidHom.id _) (MonoidHom.id _) (fun _ => rfl) δ
    h₁ h₂ hG (Measure.pi μi) μ M₁ M ν₁ ν hc₁ hc
  refine ⟨νJ, fun f φ F hF => ?_⟩
  have h := hsplit (kpTraceOrbitExtension x (kpJointOrbitFunction x f)) (kpTraceOrbitExtension y φ)
  change _ = orbitalIntegral x ν₁ (kpTraceOrbitExtension x (kpJointOrbitFunction x f)) *
    orbitalIntegral y νJ (kpTraceOrbitExtension y φ) at h
  have : ∀ i, SecondCountableTopology (LeftQuotient (C (x i))) := fun i =>
    Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap _)
  have hpi : (∫ q, kpJointOrbitFunction x f q ∂ν₁) = ∫ q, f q ∂Measure.pi νi :=
    hp.integral_comp (piCentralizerQuotientHomeomorph x).measurableEmbedding f
  rw [kpTraceOrbitExtension_integral, kpTraceOrbitExtension_integral, hpi] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  induction q using Quotient.inductionOn with
  | h g =>
    rw [hF, twistedOrbitFunction_mk]
    simp only [MonoidHom.id_apply, map_mul, map_inv, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv,
      Prod.snd_inv, kpTraceOrbitExtension_apply, kpJointOrbitFunction_mk]

end Product

variable {A Y : Type} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    (E : A × Y ≃ₜ* G) (δ : Y) (γ : G) (he : γ = E (1, δ))
    [LocallyCompactSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
    [LocallyCompactSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (D : (∀ i, H i) × J ≃ₜ* G)
local notation "x" => Prod.fst (D.symm γ)
local notation "y" => Prod.snd (D.symm γ)

include he in
/-- Remove the direct central factor `A` before evaluating a joint orbital integral. -/
theorem kpJointSplitOrbit (μ : Measure Y) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (M : Measure (C δ)) [M.IsHaarMeasure] [M.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (C δ))) (hc : IsCompatible (C δ) μ M ν)
    (μi : ∀ i, Measure (H i)) [∀ i, (μi i).IsHaarMeasure] [∀ i, (μi i).IsMulRightInvariant]
    (Mi : ∀ i, Measure (C (x i))) [∀ i, (Mi i).IsHaarMeasure] [∀ i, (Mi i).IsMulRightInvariant]
    (νi : ∀ i, Measure (LeftQuotient (C (x i)))) (hi : ∀ i, IsCompatible (C (x i)) (μi i) (Mi i) (νi i)) :
    ∃ νJ : Measure (LeftQuotient (C y)), ∀ (f : (∀ i, LeftQuotient (C (x i))) → ℂ)
      (φ : LeftQuotient (C y) → ℂ) (F : LeftQuotient (C δ) → ℂ),
      (∀ g, F (Quotient.mk _ (E.symm g).2) = f (fun i => Quotient.mk _ ((D.symm g).1 i)) *
        φ (Quotient.mk _ (D.symm g).2)) →
      (∫ q, F q ∂ν) = (∫ q, f q ∂Measure.pi νi) * ∫ q, φ q ∂νJ := by
  let α : Measure A := Measure.haar
  have hC := isClosed_twistedCentralizer (MonoidHom.id Y) continuous_id δ
  let : LocallyCompactSpace (C δ) := hC.locallyCompactSpace
  let : SecondCountableTopology (C δ) := TopologicalSpace.Subtype.secondCountableTopology (C δ : Set Y)
  let : BorelSpace (C δ) := Subtype.borelSpace (· ∈ C δ)
  let : BorelSpace (C γ) := Subtype.borelSpace (· ∈ C γ)
  have h := isCompatible_fullFactor E (MonoidHom.id G) (MonoidHom.id Y)
    (fun _ _ => rfl) δ γ he hC α μ M ν hc
  let N := fullFactorCentralizerMeasure E (MonoidHom.id G) (MonoidHom.id Y)
    (fun _ _ => rfl) δ γ he α M
  have : N.IsHaarMeasure := by
    unfold N
    rw [fullFactorCentralizerMeasure_eq_map]
    exact ContinuousMulEquiv.isHaarMeasure_map _ _
  have := E.isHaarMeasure_map (α.prod μ)
  have := isMulRightInvariant_map E (α.prod μ)
  let e := fullFactorOrbitQuotient E (MonoidHom.id G) (MonoidHom.id Y) (fun _ _ => rfl) δ γ he
  obtain ⟨νJ, hp⟩ := kpJointOrbitProduct D γ ((α.prod μ).map E) N (ν.map e) h μi Mi νi hi
  refine ⟨νJ, fun f φ F hF => ?_⟩
  have hmain := hp f φ (kpTraceFullOrbit E δ γ he F) (fun g => by rw [kpTraceFullOrbit_mk, hF])
  refine Eq.trans ?_ hmain
  rw [show ν.map e = ν.map e.toMeasurableEquiv from rfl, integral_map_equiv]
  simp [kpTraceFullOrbit, e]

end Langlands.KazhdanPatterson
