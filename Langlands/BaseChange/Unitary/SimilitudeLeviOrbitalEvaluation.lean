import Langlands.BaseChange.Unitary.SimilitudeLeviBaseOrbital

/-! # Evaluation of a family of orbital tests with fixed normalization -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Langlands.TraceFormula Langlands.QuotientIntegration

namespace Langlands.BaseChange.Unitary.OrbitalMeasuresAt

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- A common choice of orbital measures with a prescribed centralizer measure
in the ambient group and prescribed integrals for an indexed family of tests. -/
def Evaluates {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {I : Type*} (θ : H →* H) (μ : Measure H)
    (x : H) (κ : Measure H) (f : I → H → ℂ) (v : I → ℂ) : Prop :=
  ∃ m : OrbitalMeasuresAt θ μ x, m.centralizer.map Subtype.val = κ ∧
    ∀ i, Integrable (twistedOrbitFunction θ x (f i)) m.quotient ∧
      twistedOrbitalIntegral θ x m.quotient (f i) = v i

section Product
variable {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, Group (G i)]
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
  [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure]
  (σ : ∀ i, G i →* G i) (θ : (∀ i, G i) →* ∀ i, G i)
  (hσ : ∀ i, Continuous (σ i)) (hθ : ∀ x i, θ x i = σ i (x i))
  (δ : ∀ i, G i) {R : ι → Type*} [∀ i, MeasurableSpace (R i)]
  (ρ : ∀ i, Measure (R i)) (u : ∀ i, R i → G i) (hu : ∀ i, Measurable (u i))
  {I : ι → Type*} (f : ∀ i, I i → G i → ℂ) (hf : ∀ i a, Continuous (f i a))
  (v : ∀ i, I i → ℂ)

include hσ hθ hu hf in
/-- Simultaneous evaluation of products of tests. In the normalization the
map out of the product reference space is the product of the given maps. -/
theorem evaluates_pi [∀ i, (μ i).IsMulRightInvariant]
    (h : ∀ i, Evaluates (σ i) (μ i) (δ i) ((ρ i).map (u i)) (f i) (v i)) :
    Evaluates θ (Measure.pi μ) δ ((Measure.pi ρ).map (fun x i => u i (x i)))
      (fun a : ∀ i, I i => fun x => ∏ i, f i (a i) (x i)) (fun a => ∏ i, v i (a i)) := by
  unfold Evaluates at h
  choose m hm hv using h
  obtain ⟨M, hM, hprod⟩ := exists_pi μ σ θ hσ hθ δ m
  refine ⟨M, ?_, fun a => ?_⟩
  · have (i : ι) : SigmaFinite ((ρ i).map (u i)) := by
      rw [← hm i]
      let A := twistedCentralizer (σ i) (δ i)
      have hA : IsClosed (A : Set (G i)) := isClosed_twistedCentralizer _ (hσ i) _
      let : LocallyCompactSpace A := hA.locallyCompactSpace
      let : SecondCountableTopology A := Topology.IsEmbedding.subtypeVal.secondCountableTopology
      have := (m i).haar
      exact hA.isClosedEmbedding_subtypeVal.measurableEmbedding.sigmaFinite_map
    rw [hM, Measure.pi_map_pi (fun i => (hu i).aemeasurable)]
    exact congrArg Measure.pi (funext hm)
  · obtain ⟨hi, he⟩ := hprod (fun i => f i (a i)) (fun i => hf i _) (fun i => (hv i _).1)
    exact ⟨hi, he.trans (Finset.prod_congr rfl fun i _ => (hv i _).2)⟩

open Langlands.Shimura

include hσ hθ hu in
/-- Evaluation on products of double cosets at compact open levels. -/
theorem evaluates_level_pi [∀ i, (μ i).IsMulRightInvariant]
    (K : ∀ i, CompactOpenLevel (G i)) (w : ∀ i, G i → ℂ)
    (h : ∀ i, Evaluates (σ i) (μ i) (δ i) ((ρ i).map (u i))
      (fun a => levelDoubleCoset (K i) a) (w i)) :
    Evaluates θ (Measure.pi μ) δ ((Measure.pi ρ).map (fun x i => u i (x i)))
      (fun a : ∀ i, G i => fun x => ∏ i, levelDoubleCoset (K i) (a i) (x i))
      (fun a => ∏ i, w i (a i)) :=
  evaluates_pi μ σ θ hσ hθ δ ρ u hu (fun i a => levelDoubleCoset (K i) a)
    (fun i a => (levelDoubleCoset (K i) a).continuous) w h

end Product
end Langlands.BaseChange.Unitary.OrbitalMeasuresAt
