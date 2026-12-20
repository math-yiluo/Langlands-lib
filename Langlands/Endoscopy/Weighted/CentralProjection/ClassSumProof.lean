import Langlands.Endoscopy.Weighted.CentralProjection.ClassSum
import Langlands.Endoscopy.Weighted.CentralProjection.ClassPartitionProof
import Langlands.Endoscopy.Weighted.CentralProjection.QuotientChartProof
import Langlands.Endoscopy.Weighted.WeightTransportProof

/-! # Weighted integrals on the covering orbits -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CentralProjection

open QuotientIntegration ActionOrbital MulAction MeasureTheory MeasureTheory.Measure _root_.Topology
open scoped NNReal

universe u v w z i k l m n

theorem matched_chart {G : Type u} {H : Type v} [Group G] [Group H]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {j : H →* G} (hj : Continuous j) {T : Subgroup G} {S : Subgroup H} {a : G}
    [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]
    [MeasurableSpace (LeftQuotient S)] [BorelSpace (LeftQuotient S)]
    {ν : Measure (LeftQuotient T)} {ν' : Measure (LeftQuotient S)}
    (D : MatchedHaar j T S a ν ν') (hs : IsStabilizer j T S a) :
    IsOpenEmbedding (chart hs) ∧ ν'.map (chart hs) = ν.restrict (Set.range (chart hs)) := by
  let := D.hg
  let := D.hh
  let := D.ht
  let := D.hs
  let := D.rt
  let := D.rs
  let := D.regT
  let := D.regS
  exact quotientChart j hj T S D.closedT D.closedS D.dg D.dh D.dt D.ds ν ν'
    D.compatible D.compatible' a hs D.product

theorem integral_on_charts {I : Type*} [Fintype I] {Q : Type*} [MeasurableSpace Q]
    {R : I → Type*} [∀ i, MeasurableSpace (R i)] {ν : Measure Q} (ν' : ∀ i, Measure (R i))
    (ι : ∀ i, R i → Q) (hpart : ∀ q, ∃! i, q ∈ Set.range (ι i))
    (hm : ∀ i, MeasurableEmbedding (ι i) ∧ (ν' i).map (ι i) = ν.restrict (Set.range (ι i)))
    (F : Q → ℂ) (hF : Integrable F ν) :
    (∫ q, F q ∂ν) = ∑ i, ∫ r, F (ι i r) ∂ν' i := by
  have huniv : (⋃ i, Set.range (ι i)) = Set.univ := by
    exact Set.eq_univ_of_forall fun q => Set.mem_iUnion.mpr (hpart q).exists
  have hdisj : Pairwise (fun i j => Disjoint (Set.range (ι i)) (Set.range (ι j))) := by
    intro i j hne
    exact Set.disjoint_left.mpr fun q hi hj => hne ((hpart q).unique hi hj)
  have h := integral_iUnion_fintype (fun i => (hm i).1.measurableSet_range)
    hdisj (fun _ => hF.integrableOn)
  rw [huniv, Measure.restrict_univ] at h
  rw [h]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← (hm i).2, (hm i).1.integral_map]

private theorem vertices_weight {P : Type l} [Finite P]
    {V : Type m} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {W : Type n} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    {μ : Measure V} [μ.IsAddHaarMeasure] {μ' : Measure W} [μ'.IsAddHaarMeasure]
    (e : W ≃ₗ[ℝ] V) (hm : μ = μ'.map e) {Z : P → V} {Z' : P → W}
    (hz : ∃ t, ∀ p, Z p = t + e (Z' p)) : arthurWeight μ Z = arthurWeight μ' Z' := by
  obtain ⟨t, ht⟩ := hz
  rw [funext ht]
  simpa using weightTransport μ' μ e 1 one_pos (by simpa using hm) 1 one_pos t Z'

set_option maxHeartbeats 800000 in
theorem classSum : ClassSumStatement.{u,v,w,z,i,k,l,m,n} := by
  classical
  intro G H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A B _ _ I J _ _ j _ hj M gen f hf he X Y
    hxy x y hx hy hreg D _ _ _ _ ν ν' haar P _ V _ _ _ _ _ W _ _ _ _ _ μ _ μ' _ e hm
    Z Z' hv U U' hu hint c
  refine Eq.trans ?_ (Fintype.sum_fiberwise D.p _)
  refine Finset.sum_congr rfl ?_
  intro i _
  obtain ⟨hs, hpart⟩ := (classPartition j M gen f hf he X Y hxy x y hx hy hreg).2 D i
  have hm' := fun r => matched_chart hj (haar i r) (hs r)
  have hsum := integral_on_charts (R := fun r : Fiber D.p i => LeftQuotient (stabilizer H (y r.val)))
    (fun r : Fiber D.p i => ν' r.val)
    (fun r => chart (hs r)) hpart (fun r => ⟨(hm' r).1.measurableEmbedding, (hm' r).2⟩)
    _ (hint i)
  unfold arthurIntegral
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨r, rfl⟩ _
  apply congrArg (c (D.p r) * ·)
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro q
  induction q using Quotient.inductionOn with
  | h b =>
    change (arthurWeight μ (Z (D.p r) (Quotient.mk _ (D.a r * j b))) : ℂ) *
      unitTest U (((D.a r : G) * j b)⁻¹ • x (D.p r)) =
      (arthurWeight μ' (Z' r (Quotient.mk _ b)) : ℂ) * unitTest U' (b⁻¹ • y r)
    rw [vertices_weight e hm (hv r b), mul_inv_rev, mul_smul, D.eqn, ← map_inv, ← he]
    simp only [unitTest, Set.indicator_apply, hu]

end Langlands.Endoscopy.Weighted.CentralProjection
