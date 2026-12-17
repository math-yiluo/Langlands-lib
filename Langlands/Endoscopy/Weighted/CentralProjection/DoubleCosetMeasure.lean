import Langlands.Endoscopy.Weighted.CentralProjection.ClassSum

/-! # Decomposing the stabilizer quotient by covering double cosets -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CentralProjection

open QuotientIntegration MeasureTheory _root_.Topology

universe u v i

/-- Representatives in `R` suffice to disintegrate the entire quotient by `T`.
Each measure is transported without a scalar by the chart `h ↦ aᵢ j(h)`. -/
def DoubleCosetMeasureStatement : Prop :=
  ∀ {G : Type u} {H : Type v} [Group G] [Group H]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (j : H →* G) [j.range.Normal], Continuous j →
    ∀ (R T : Subgroup G), T ≤ R → GeneratesModuloCover j R →
    ∀ {I : Type i} [Fintype I] (a : I → R),
      (∀ r : R, ∃! i, ∃ t : T, ∃ h : R.comap j, r.val = t.val * (a i).val * j h.val) →
    ∀ (S : I → Subgroup H) (hs : ∀ i, IsStabilizer j T (S i) (a i))
      [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]
      [∀ i, MeasurableSpace (LeftQuotient (S i))] [∀ i, BorelSpace (LeftQuotient (S i))]
      (ν : Measure (LeftQuotient T)) (ν' : ∀ i, Measure (LeftQuotient (S i))),
      (∀ i, MatchedHaar j T (S i) (a i) ν (ν' i)) →
      (∀ q, ∃! i, q ∈ Set.range (chart (hs i))) ∧
      (∀ i, IsOpenEmbedding (chart (hs i)) ∧
        (ν' i).map (chart (hs i)) = ν.restrict (Set.range (chart (hs i)))) ∧
      ν = ∑ i, (ν' i).map (chart (hs i)) ∧
      ∀ f : LeftQuotient T → ℂ, Integrable f ν →
        (∫ q, f q ∂ν) = ∑ i, ∫ q, f (chart (hs i) q) ∂ν' i

end Langlands.Endoscopy.Weighted.CentralProjection
