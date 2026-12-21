import Langlands.Endoscopy.Weighted.ParabolicComparison

/-! # Joint measure for the orbital quotient and the unipotent substitution -/

noncomputable section
open MeasureTheory Topology Langlands.QuotientIntegration Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer
open scoped NNReal ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w z t

/-- Recover the varying commutator from conjugation by using the parabolic embedding. -/
theorem ParabolicMeasures.continuous_change
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {Y : Type z} [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace M Y}
    {A : Subgroup M} {H : Subgroup G} (D : ParabolicMeasures B C A H)
    (p : Y) (hl : A ≤ C.centralizer p) : Continuous (D.change p hl) := by
  have hy : Continuous (cosetOrbit C p hl) := by
    apply (leftQuotient_isOpenQuotientMap A).isQuotientMap.continuous_iff.mpr
    exact (ParabolicChart.continuous_conj C D.P.levi).comp (continuous_id.prodMk continuous_const)
  have h : Continuous fun s : D.Source =>
      (cosetOrbit C p hl s.1, D.P.commutator (cosetOrbit C p hl s.1) s.2.1) := by
    apply D.P.product.isEmbedding.continuous_iff.mpr
    simp only [Function.comp_def, ← D.P.conj_U]
    exact (ParabolicChart.continuous_conj B D.P.ambient).comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
        (D.P.continuous_j.comp (hy.comp continuous_fst)))
  exact continuous_fst.prodMk (h.snd.prodMk (continuous_snd.comp continuous_snd))

/-- The Iwasawa quotient and the commutator substitution give the two marginals
of the same pushforward, with the full compact mass on the coordinate side. -/
theorem parabolicComparison : ParabolicComparisonStatement.{u, v, w, z, t} := by
  intro G _ _ _ _ _ _ _ _ X _ _ M _ _ _ _ _ _ _ _ Y _ _ B C A H D p hl hr a hJ
  let : SecondCountableTopology D.P.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology D.P.K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace D.P.U := D.P.closed.locallyCompactSpace
  let : CompactSpace D.P.K := isCompact_iff_compactSpace.mp D.P.compact
  let : SecondCountableTopology (LeftQuotient A) :=
    (leftQuotient_isOpenQuotientMap A).secondCountableTopology
  let : LocallyCompactSpace (LeftQuotient A) := leftQuotient_locallyCompactSpace A
  let : D.l.ν.Regular := D.l.compat.regular
  have huk : Continuous D.P.uk := by unfold ParabolicChart.uk; fun_prop
  have hq : Continuous D.quotient := continuous_quotientProductMap A H D.P.i D.P.uk huk _
  have hc := D.continuous_change p hl
  have hquot : MeasurePreserving D.quotient D.product D.r.ν :=
    ⟨hq.measurable, (D.P.quotientMeasure D.dg D.dm D.iwasawa A H D.l D.r D.e D.he D.hp).symm⟩
  have hscaled := hquot.smul_measure (a : ℝ≥0∞)
  have hchange : MeasurePreserving (D.change p hl) ((a : ℝ≥0∞) • D.product) D.product := by
    unfold ParabolicMeasures.product
    rw [← Measure.prod_smul_right]
    refine (MeasurePreserving.id D.l.ν).skew_product
      (g := fun x => Prod.map (D.P.commutator (cosetOrbit C p hl x)) id) hc.measurable.snd ?_
    apply ae_of_all
    intro x
    induction x using Quotient.inductionOn with
    | h m =>
      have hm : Measurable (D.P.commutator (C.conj m p)) :=
        (((D.P.adU (C.conj m p)).symm.continuous.comp continuous_inv).mul continuous_id).measurable
      change Measure.map (Prod.map (D.P.commutator (C.conj m p)) id) _ = _
      rw [Measure.map_smul _ (hm.prodMap measurable_id).aemeasurable,
        ← Measure.map_prod_map _ _ hm measurable_id, (hJ.2 m).1, Measure.map_id,
        Measure.prod_smul_left, smul_smul,
        ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hJ.1.ne') ENNReal.coe_ne_top, one_smul]
  refine ⟨hq, hc, ?_, hscaled, hchange, ?_⟩
  · rintro ⟨x, u, k⟩
    induction x using Quotient.inductionOn with
    | h m => exact D.P.conj_iuk p m u k
  · intro Z _ μ f hf
    have hdrop : MeasurePreserving (fun s : D.Source => (s.1, s.2.1)) D.product D.marginal := by
      have hfst : MeasurePreserving Prod.fst ((D.l.ν.prod D.P.du).prod D.P.dk) D.marginal :=
        ⟨measurable_fst, Measure.map_fst_prod⟩
      exact hfst.comp ((measurePreserving_prodAssoc D.l.ν D.P.du D.P.dk).symm
        MeasurableEquiv.prodAssoc)
    have hs := hf.comp (hdrop.comp hchange)
    have hpair : Measurable (D.pair p hl f) := hq.measurable.prodMk hs.measurable
    refine ⟨hpair, ⟨measurable_fst, ?_⟩, ⟨measurable_snd, ?_⟩⟩
    · rw [Measure.map_map measurable_fst hpair]
      exact hscaled.map_eq
    · rw [Measure.map_map measurable_snd hpair]
      exact hs.map_eq

end Langlands.Endoscopy.Weighted.Unramified
