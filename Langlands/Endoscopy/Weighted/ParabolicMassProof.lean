import Langlands.Endoscopy.Weighted.ParabolicMass
import Langlands.Endoscopy.Weighted.ParabolicComparisonProof
import Langlands.Endoscopy.Weighted.MassProductProof

/-! # Positive mass under bounded parabolic motion -/

noncomputable section
open MeasureTheory Filter Topology Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer
open scoped NNReal ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w z t e

namespace ParabolicMotion

private theorem orbit_continuous {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {X : Type*} [TopologicalSpace X] {B : TwistedSpace G X}
    (ht : B.IsTopological) {p : X} {H : Subgroup G} (h : H ≤ B.centralizer p) :
    Continuous (cosetOrbit B p h) := by
  apply (leftQuotient_isOpenQuotientMap H).isQuotientMap.continuous_iff.2
  exact (ParabolicChart.continuous_conj B ht).comp (continuous_id.prodMk continuous_const)

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
  {Y : Type z} [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace M Y}
  {A : Subgroup M} {H : Subgroup G} {T : Type t} {l : Filter T} {a : T → ℝ≥0}
  (U : ParabolicMotion B C A H l a)

private theorem region_measurable [T2Space X] {S : Set X} (hS : IsCompact S) (b : T) :
    MeasurableSet (U.region S b) :=
  (hS.isClosed.preimage (orbit_continuous U.D.P.ambient (U.hr b))).measurableSet

/-- Undo the translating element after projecting the compact parabolic preimage. -/
private theorem finite_region [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [T2Space Y] (hfin : U.locallyFinite) {S : Set X} (hS : IsCompact S) :
    ∃ L : Set (LeftQuotient A × U.D.P.U), MeasurableSet L ∧ U.D.marginal L ≠ ∞ ∧
      ∀ᶠ b in l, ∀ s : U.D.Source, U.D.point (U.p b) (U.hl b) s ∈ S → (s.1, s.2.1) ∈ L := by
  obtain ⟨D, hD, hb⟩ := U.bounded
  let R := U.D.P.conjPreimage S
  have hR : IsCompact R := U.D.P.isCompact_conjPreimage hS
  let F : M × Y → Y := fun q => C.left q.1⁻¹ q.2
  have hF : Continuous F :=
    U.D.P.levi.continuous_left.comp (continuous_fst.inv.prodMk continuous_snd)
  let L := F '' (D ×ˢ (Prod.fst '' R))
  have hL : IsCompact L := (hD.prod (hR.image continuous_fst)).image hF
  have hN := hR.image continuous_snd
  refine ⟨(cosetOrbit C U.y U.hy ⁻¹' L) ×ˢ (Prod.snd '' R), ?_, ?_, ?_⟩
  · exact (hL.isClosed.preimage (orbit_continuous U.D.P.levi U.hy)).measurableSet.prod
      hN.measurableSet
  · let : CompactSpace U.D.P.K := isCompact_iff_compactSpace.mp U.D.P.compact
    let : LocallyCompactSpace U.D.P.U := U.D.P.closed.locallyCompactSpace
    let : SecondCountableTopology U.D.P.U := IsEmbedding.subtypeVal.secondCountableTopology
    rw [ParabolicMeasures.marginal, Measure.smul_apply, smul_eq_mul, Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top _ _)
      (ENNReal.mul_ne_top (hfin L hL) hN.measure_lt_top.ne)
  · filter_upwards [hb] with b h
    obtain ⟨d, hd, he⟩ := h
    intro s hs
    have hr : (cosetOrbit C (U.p b) (U.hl b) s.1, s.2.1) ∈ R :=
      U.D.P.mem_conjPreimage s.2.2 hs
    refine ⟨⟨(d, cosetOrbit C (U.p b) (U.hl b) s.1), ⟨hd, ⟨_, hr, rfl⟩⟩, ?_⟩, ⟨_, hr, rfl⟩⟩
    simp only [F, he, ← C.mul_left, inv_mul_cancel, C.one_left]

/-- The bounded family of points above a compact part of the reference chart. -/
private theorem compact_image {E : Set (LeftQuotient A × U.D.P.U)} (hE : IsCompact E) :
    ∃ S : Set X, IsCompact S ∧ ∀ᶠ b in l, ∀ s : U.D.Source,
      (s.1, s.2.1) ∈ E → U.D.point (U.p b) (U.hl b) s ∈ S := by
  obtain ⟨D, hD, hb⟩ := U.bounded
  let : CompactSpace U.D.P.K := isCompact_iff_compactSpace.mp U.D.P.compact
  let F : M × (LeftQuotient A × U.D.P.U) × U.D.P.K → X := fun q =>
    B.conj q.2.2.val (B.right (U.D.P.j (C.left q.1 (cosetOrbit C U.y U.hy q.2.1.1))) q.2.1.2.val)
  have hF : Continuous F := U.D.P.continuous_conjRight.comp
    ((U.D.P.levi.continuous_left.comp (continuous_fst.prodMk
      ((orbit_continuous U.D.P.levi U.hy).comp (continuous_snd.fst.fst)))).prodMk
        (continuous_snd.fst.snd.prodMk continuous_snd.snd))
  refine ⟨_, (hD.prod (hE.prod isCompact_univ)).image hF, ?_⟩
  filter_upwards [hb] with b h
  obtain ⟨d, hd, he⟩ := h
  intro s hs
  refine ⟨(d, (s.1, s.2.1), s.2.2), ⟨hd, hs, Set.mem_univ _⟩, ?_⟩
  simp only [F, ParabolicMeasures.point, he]

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace M] [SecondCountableTopology M]

private theorem compact_subset {K : Set (LeftQuotient A × U.D.P.U)} (hK : MeasurableSet K)
    (hpos : 0 < U.D.marginal K) (hfin : U.D.marginal K ≠ ∞) :
    ∃ E ⊆ K, IsCompact E ∧ MeasurableSet E ∧ 0 < U.D.marginal E := by
  let : SecondCountableTopology U.D.P.U := IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace U.D.P.U := U.D.P.closed.locallyCompactSpace
  let : SecondCountableTopology (LeftQuotient A) :=
    (leftQuotient_isOpenQuotientMap A).secondCountableTopology
  let : LocallyCompactSpace (LeftQuotient A) := leftQuotient_locallyCompactSpace A
  let : T2Space (LeftQuotient A) := leftQuotient_t2Space A U.D.l.closed
  let : U.D.l.ν.Regular := U.D.l.compat.regular
  let : U.D.marginal.InnerRegularCompactLTTop := by
    unfold ParabolicMeasures.marginal
    infer_instance
  obtain ⟨E, hEK, hE, he⟩ := hK.exists_lt_isCompact_of_ne_top hfin hpos
  exact ⟨E, hEK, hE, hE.measurableSet, he⟩

variable [T2Space X] [T2Space M] [T2Space Y]

/-- Push a measurable comparison to the joint distribution in the marginal coordinates. -/
private theorem joint_of_ae
    {b : T} (hj : U.D.P.Jacobian (U.p b) (a b))
    (P : LeftQuotient H × (LeftQuotient A × U.D.P.U) → Prop) (hm : MeasurableSet {x | P x})
    (h : ∀ᵐ s ∂U.D.product,
      cosetOrbit B (U.D.P.j (U.p b)) (U.hr b) (U.D.quotient s) =
        U.D.point (U.p b) (U.hl b) (U.D.change (U.p b) (U.hl b) s) →
      P (U.D.pair (U.p b) (U.hl b) id s)) :
    ∃ π, Joint (U.measure b) U.D.marginal π ∧ ∀ᵐ x ∂π, P x := by
  obtain ⟨_, _, ho, _, _, hc⟩ :=
    parabolicComparison.{u,v,w,z,max w u} U.D (U.p b) (U.hl b) (U.hr b) (a b) hj
  obtain ⟨hp, hπ⟩ := hc _ _ id (MeasurePreserving.id U.D.marginal)
  refine ⟨_, hπ, (ae_map_iff hp.aemeasurable hm).mpr ?_⟩
  exact Measure.ae_smul_measure (h.mono fun s hs => hs (ho s)) _

private theorem inChart
    (r : T → LeftQuotient H → ℝ) (hr : U.factor r) (S : Set X) (hS : IsCompact S) :
    InChart.{t,u,max w u} l U.measure (U.region S) r := by
  obtain ⟨hfin, hmr, h, hmh, hrep, hlim⟩ := hr
  obtain ⟨L, hmL, hfL, hw⟩ := U.finite_region hfin hS
  refine ⟨_, _, U.D.marginal, L, h, hmL, hfL, hmh, ae_restrict_of_ae hlim, ?_⟩
  filter_upwards [U.jac, hw, hrep] with b hj hb he
  refine U.joint_of_ae hj _ ?_ ?_
  · exact MeasurableSet.imp ((U.region_measurable hS b).preimage measurable_fst)
      ((hmL.preimage measurable_snd).inter
        (measurableSet_eq_fun ((hmr b).comp measurable_fst) ((hmh b).comp measurable_snd)))
  · filter_upwards [he] with s hs
    intro ho hx
    refine ⟨hb (U.D.change (U.p b) (U.hl b) s) ?_, hs⟩
    rw [← ho]
    exact hx

private theorem productChart
    {Z : Type e} [MeasurableSpace Z] {μ : Measure Z} {f : LeftQuotient A × U.D.P.U → Z}
    (hf : MeasurePreserving f U.D.marginal μ) {K : Set Z} (hK : MeasurableSet K)
    (hpos : 0 < μ K) (hfin : μ K ≠ ∞) {W : T → Z → ℝ} (hW : ∀ b, Measurable (W b))
    {g : T → LeftQuotient H → ℝ} (hg : ∀ b, Measurable (g b)) (he : U.onRegion f K W g) :
    ∃ S : Set X, IsCompact S ∧ ProductChart l U.measure (U.region S) U.D.marginal
      (f ⁻¹' K) (fun b => W b ∘ f) g := by
  have hm := hf.measure_preimage hK.nullMeasurableSet
  rw [← hm] at hpos hfin
  obtain ⟨E, hEK, hE, hmE, heE⟩ := U.compact_subset (hK.preimage hf.measurable) hpos hfin
  obtain ⟨S, hS, hw⟩ := U.compact_image hE
  refine ⟨S, hS, E, hEK, hmE, heE, ne_top_of_le_ne_top hfin (measure_mono hEK), ?_⟩
  filter_upwards [U.jac, hw, he] with b hj hb heq
  refine U.joint_of_ae hj _ ?_ ?_
  · exact MeasurableSet.imp (hmE.preimage measurable_snd)
      (((U.region_measurable hS b).preimage measurable_fst).inter
        (measurableSet_eq_fun (((hW b).comp hf.measurable).comp measurable_snd)
          ((hg b).comp measurable_fst)))
  · filter_upwards [heq] with s hs
    intro ho hx
    refine ⟨?_, hs (hEK hx)⟩
    exact Set.mem_preimage.mpr (ho.symm ▸ hb (U.D.change (U.p b) (U.hl b) s) hx)

end ParabolicMotion

private theorem positiveMass_map {T Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    {l : Filter T} {μ : Measure Z} {ν : Measure Y} {f : Y → Z} (hf : MeasurePreserving f ν μ)
    {K : Set Z} (hK : MeasurableSet K) {W : T → Z → ℝ} (hW : ∀ b, Measurable (W b))
    (h : PositiveMass l ν (f ⁻¹' K) (fun b => W b ∘ f)) : PositiveMass l μ K W := by
  obtain ⟨δ, c, M, hd, hc, hM, h⟩ := h
  refine ⟨δ, c, M, hd, hc, hM, ?_⟩
  filter_upwards [h] with b hb
  have hm : MeasurableSet {x | x ∈ K ∧ c ≤ W b x ∧ W b x ≤ M} :=
    hK.inter (measurableSet_Icc.preimage (hW b))
  rw [← hf.measure_preimage hm.nullMeasurableSet]
  exact hb

/-- Compact ambient control for each factor and positive mass for the product. -/
theorem parabolicMass : ParabolicMassStatement.{u,v,w,z,t,e} := by
  intro G _ _ _ _ _ _ _ _ X _ _ M _ _ _ _ _ _ _ _ Y _ _ B C A H T l _ a U
  refine ⟨U.inChart, ?_⟩
  intro Z _ μ f hf K hK hpos hfin W hW J _ V r hr hν hp he
  have hmr : ∀ j b, Measurable (r j b) := fun j => (hr j).2.1
  have hg : ∀ b, Measurable (fun x => ∏ j, r j b x) :=
    fun b => Finset.measurable_prod _ (fun j _ => hmr j b)
  obtain ⟨S, hS, hchart⟩ := U.productChart hf hK hpos hfin hW hg he
  apply positiveMass_map hf hK hW
  refine productMass.{t,u,max w u,max w u} T l _ U.measure (U.region S)
    (U.region_measurable hS) J r hmr ?_ _ _ _ _ hchart
  intro j
  have hmeasure : (V j).measure = U.measure := by
    funext b
    simp only [ParabolicMotion.measure, hν]
  have hregion : (V j).region S = U.region S := by
    funext b
    unfold ParabolicMotion.region
    congr 1
    funext x
    induction x using Quotient.inductionOn with
    | h g => exact congrArg (B.conj g) (hp j b)
  rw [← hmeasure, ← hregion]
  exact (V j).inChart (r j) (hr j) S hS

end Langlands.Endoscopy.Weighted.Unramified
