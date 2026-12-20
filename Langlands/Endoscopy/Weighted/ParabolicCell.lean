import Langlands.Analysis.Local.QuotientProductPushforward

/-! # Quotient measure on a parabolic cell at a compact open subgroup -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open MeasureTheory MeasureTheory.Measure QuotientIntegration Topology
open scoped ENNReal

universe g m u

/-- The measure formula for one cell of a parabolic double coset decomposition.
`i` and `j` are the maps of the Levi and the radical into the ambient group.
The subgroups `A` and `H` describe the same stabilizer in the two groups. -/
def ParabolicCellStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G]
    {M : Type m} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [LocallyCompactSpace M]
    [SecondCountableTopology M]
    {U : Type u} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    [MeasurableSpace U] [BorelSpace U] [T2Space U] [LocallyCompactSpace U]
    [SecondCountableTopology U]
    (i : M →ₜ* G) (j : U →ₜ* G) (K : OpenSubgroup G),
    IsClosedEmbedding i → IsClosedEmbedding j → IsCompact (K : Set G) →
    (∀ (a : M) (b : U), ∃ c : U, j b * i a = i a * j c) →
    (∀ (a : M) (b : U), i a * j b ∈ K → i a ∈ K) →
    ∀ (A : Subgroup M) (H : Subgroup G), IsClosed (A : Set M) → IsClosed (H : Set G) →
    ∀ [MeasurableSpace A] [BorelSpace A] [MeasurableSpace H] [BorelSpace H]
      [MeasurableSpace (LeftQuotient A)] [BorelSpace (LeftQuotient A)]
      [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
      (e : A ≃ₜ* H) (he : ∀ a : A, (e a).val = i a.val)
      (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M) [dm.IsHaarMeasure]
      (du : Measure U) [du.IsHaarMeasure]
      (da : Measure A) [da.IsHaarMeasure] [da.IsMulRightInvariant]
      (dh : Measure H) [dh.IsHaarMeasure] [dh.IsMulRightInvariant], da.map e = dh →
    ∀ (ν : Measure (LeftQuotient A)) (ω : Measure (LeftQuotient H)),
      IsCompatible A dm da ν → IsCompatible H dg dh ω →
    ∀ n : G,
      let cell := {g : G | ∃ a b, (i a * j b)⁻¹ * g ∈ K}
      let region := (rightTranslate H n) '' (leftQuotientMap H '' cell)
      let c := dm (i ⁻¹' (K : Set G)) * du (j ⁻¹' (K : Set G))
      let q := quotientProductMap A H i (fun p : U × G => j p.1 * p.2)
        (fun a => he a ▸ (e a).property)
      IsOpen region ∧ 0 < c ∧ c < ⊤ ∧
        MeasurePreserving (rightTranslate H n ∘ q)
          (c⁻¹ • ν.prod (du.prod (dg.restrict (K : Set G)))) (ω.restrict region)

end Langlands.Endoscopy.Weighted
