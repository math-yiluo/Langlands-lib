import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.BaseChange.RegularOrbitalProfiles
import Langlands.TraceFormula.PiTwistedOrbitalIntegralProof

/-! # Orbital measures for a finite product of leading factors -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open MeasureTheory _root_.Topology Langlands.QuotientIntegration Langlands.TraceFormula

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Point

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H]

/-- Centralizer and compatible quotient measures at one twisted conjugacy class. -/
structure OrbitalMeasuresAt (σ : H →* H) (μ : Measure H) (x : H) where
  centralizer : Measure (twistedCentralizer σ x)
  quotient : Measure (LeftQuotient (twistedCentralizer σ x))
  haar : centralizer.IsHaarMeasure
  rightInvariant : centralizer.IsMulRightInvariant
  compatible : let _ := rightInvariant
    IsCompatible (twistedCentralizer σ x) μ centralizer quotient

/-- Restriction of a family of measures to one element. -/
def OrbitalMeasuresAt.ofFamily {σ : H →* H} {μ : Measure H} {R : Set H}
    (o : RegularOrbitalMeasures σ μ R) (x : R) : OrbitalMeasuresAt σ μ x.val :=
  ⟨o.centralizer x, o.quotient x, o.haar x, o.rightInvariant x, o.compatible x⟩

end Point

namespace OrbitalMeasuresAt

variable {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, Group (G i)]
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
  [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure]
  (σ : ∀ i, G i →* G i) (θ : (∀ i, G i) →* ∀ i, G i)
  (hσ : ∀ i, Continuous (σ i)) (hθ : ∀ x i, θ x i = σ i (x i))
  (δ : ∀ i, G i) (m : ∀ i, OrbitalMeasuresAt (σ i) (μ i) (δ i))

set_option maxHeartbeats 1500000 in
include hσ hθ in
/-- The factor centralizer measures determine a product normalization. With this
normalization the integrals of tensor products factor, including integrability. -/
theorem exists_pi [∀ i, (μ i).IsMulRightInvariant] :
    ∃ M : OrbitalMeasuresAt θ (Measure.pi μ) δ,
      M.centralizer.map Subtype.val = Measure.pi (fun i => (m i).centralizer.map Subtype.val) ∧
      ∀ f : ∀ i, G i → ℂ, (∀ i, Continuous (f i)) →
        (∀ i, Integrable (twistedOrbitFunction (σ i) (δ i) (f i)) (m i).quotient) →
        Integrable (twistedOrbitFunction θ δ (fun x => ∏ i, f i (x i))) M.quotient ∧
        twistedOrbitalIntegral θ δ M.quotient (fun x => ∏ i, f i (x i)) =
          ∏ i, twistedOrbitalIntegral (σ i) (δ i) (m i).quotient (f i) := by
  classical
  let C := twistedCentralizer θ δ
  let A (i : ι) := twistedCentralizer (σ i) (δ i)
  have hθc : Continuous θ := continuous_pi fun i => by
    simp only [hθ]
    exact (hσ i).comp (continuous_apply i)
  have hC : IsClosed (C : Set (∀ i, G i)) := isClosed_twistedCentralizer θ hθc δ
  have hA (i : ι) : IsClosed (A i : Set (G i)) := isClosed_twistedCentralizer (σ i) (hσ i) (δ i)
  let : LocallyCompactSpace C := hC.locallyCompactSpace
  let : SecondCountableTopology C := IsEmbedding.subtypeVal.secondCountableTopology
  let (i : ι) : LocallyCompactSpace (A i) := (hA i).locallyCompactSpace
  let (i : ι) : SecondCountableTopology (A i) := IsEmbedding.subtypeVal.secondCountableTopology
  let κ (i : ι) : Measure (A i) := (m i).centralizer
  have (i : ι) : (κ i).IsHaarMeasure := (m i).haar
  have (i : ι) : (κ i).IsMulRightInvariant := (m i).rightInvariant
  have hpi : C = Subgroup.pi Set.univ A := by
    ext x
    simp only [C, A, Subgroup.mem_pi, mem_twistedCentralizer, Set.mem_univ, true_implies,
      funext_iff, Pi.mul_apply, Pi.inv_apply, hθ]
  let e : C ≃ₜ* ∀ i, A i :=
    (subgroupContinuousMulEquiv (ContinuousMulEquiv.refl _) C
      (Subgroup.pi Set.univ A) (fun _ => by rw [hpi]; rfl)).trans (piSubgroupHomeomorph A)
  let ρ : Measure C := Measure.map e.symm (Measure.pi κ)
  have hρ : ρ.IsHaarMeasure := e.symm.isHaarMeasure_map _
  have hr : ρ.IsMulRightInvariant := isMulRightInvariant_map e.symm _
  have hmap : ρ.map Subtype.val = Measure.pi (fun i => (κ i).map Subtype.val) := by
    have (i : ι) : SigmaFinite ((κ i).map (Subtype.val : A i → G i)) :=
      (hA i).isClosedEmbedding_subtypeVal.measurableEmbedding.sigmaFinite_map
    unfold ρ
    have he : Measurable (e.symm : (∀ i, A i) → C) := e.symm.continuous.measurable
    rw [Measure.map_map measurable_subtype_coe he]
    exact Measure.pi_map_pi (fun _ => measurable_subtype_coe.aemeasurable)
  obtain ⟨ν, hc⟩ := compatibleMeasureExists C hC (Measure.pi μ) ρ
  refine ⟨⟨ρ, ν, hρ, hr, hc⟩, hmap, ?_⟩
  exact @piTwistedOrbitalIntegral ι inferInstance G inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance μ inferInstance σ θ
    hσ hθ δ (fun i => leftQuotientMeasurableSpace (A i)) (fun i => leftQuotient_borelSpace (A i))
    (leftQuotientMeasurableSpace C) (leftQuotient_borelSpace C) κ (fun i => (m i).rightInvariant)
    (fun i => (m i).haar.toIsFiniteMeasureOnCompacts) (fun i => (m i).haar.toIsOpenPosMeasure)
    ρ hr inferInstance inferInstance (fun i => (m i).quotient) ν (fun i => (m i).compatible) hc hmap

end OrbitalMeasuresAt

end Langlands.BaseChange.Unitary
