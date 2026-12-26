import Langlands.Endoscopy.Weighted.RaoQuotient

/-! # Proof of the compact Levi factor in the unipotent measure formula -/

noncomputable section
open MeasureTheory Topology Langlands.QuotientIntegration Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer
open scoped NNReal ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w z t m n

/-- Exchange of the two middle factors in a product of four s-finite measures. -/
private theorem measurePreserving_exchange {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    MeasurePreserving (fun p : (α × β) × (γ × δ) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc : (α × β) × (γ × δ) ≃ᵐ _)
      ((μa.prod μb).prod (μc.prod μd)) (μa.prod (μb.prod (μc.prod μd))) :=
    measurePreserving_prodAssoc μa μb (μc.prod μd)
  have h2 : MeasurePreserving (Prod.map id (MeasurableEquiv.prodAssoc : (β × γ) × δ ≃ᵐ _).symm)
      (μa.prod (μb.prod (μc.prod μd))) (μa.prod ((μb.prod μc).prod μd)) :=
    (MeasurePreserving.id μa).prod
      ((measurePreserving_prodAssoc μb μc μd).symm MeasurableEquiv.prodAssoc)
  have h3 : MeasurePreserving (Prod.map id (Prod.map Prod.swap id) : α × ((β × γ) × δ) → _)
      (μa.prod ((μb.prod μc).prod μd)) (μa.prod ((μc.prod μb).prod μd)) :=
    (MeasurePreserving.id μa).prod
      ((Measure.measurePreserving_swap (μ := μb) (ν := μc)).prod (MeasurePreserving.id μd))
  have h4 : MeasurePreserving (Prod.map id (MeasurableEquiv.prodAssoc : (γ × β) × δ ≃ᵐ _))
      (μa.prod ((μc.prod μb).prod μd)) (μa.prod (μc.prod (μb.prod μd))) :=
    (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μb μd)
  have h5 : MeasurePreserving (MeasurableEquiv.prodAssoc : (α × γ) × (β × δ) ≃ᵐ _).symm
      (μa.prod (μc.prod (μb.prod μd))) ((μa.prod μc).prod (μb.prod μd)) :=
    (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm MeasurableEquiv.prodAssoc
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

/-- A topological automorphism preserves a Haar measure as soon as it preserves a
measurable set of finite positive measure, by uniqueness of Haar measure. -/
private theorem map_eq_self_of_preimage_eq {U : Type*} [Group U] [TopologicalSpace U]
    [IsTopologicalGroup U] [MeasurableSpace U] [BorelSpace U] [LocallyCompactSpace U]
    [SecondCountableTopology U] (μ : Measure U) [μ.IsHaarMeasure] (e : U ≃ₜ* U) {S : Set U}
    (hS : MeasurableSet S) (he : e ⁻¹' S = S) (h0 : μ S ≠ 0) (hT : μ S ≠ ∞) :
    μ.map e = μ := by
  have h := Measure.isMulLeftInvariant_eq_smul (μ.map e) μ
  have hc : (Measure.haarScalarFactor (μ.map e) μ : ℝ≥0∞) * μ S = μ S := by
    have hS' := congrArg (fun ν : Measure U => ν S) h
    simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hS'
    rw [← hS', Measure.map_apply (map_continuous e).measurable hS, he]
  rw [ENNReal.mul_eq_right h0 hT, ENNReal.coe_eq_one] at hc
  rw [hc, one_smul] at h
  exact h

namespace LeviAverage

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
  {Y : Type z} [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace M Y}
  {A : Subgroup M} {H : Subgroup G} {D : ParabolicMeasures B C A H}
  {E : Type t} [MeasurableSpace E] {J : Type m} [MeasurableSpace J]
  {N : Type n} [MeasurableSpace N]
  {dy : Measure J} {ν : Measure E} {dn : Measure N} (V : LeviAverage D dy ν dn)

/-- Conjugation `u ↦ i(l)⁻¹ u i(l)` of the radical by an element `l` of the compact
Levi subgroup, as a topological automorphism of the radical. -/
def conj (l : V.L) : D.P.U ≃ₜ* D.P.U where
  toFun x := ⟨_, V.normalizes l x⟩
  invFun x := ⟨_, V.normalizes l⁻¹ x⟩
  left_inv x := Subtype.ext (by simp [mul_assoc])
  right_inv x := Subtype.ext (by simp [mul_assoc])
  map_mul' x y := Subtype.ext (by simp [mul_assoc])
  continuous_toFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  continuous_invFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

@[simp] theorem conj_apply_val (l : V.L) (x : D.P.U) :
    (V.conj l x).val = (D.P.i l.val)⁻¹ * x.val * D.P.i l.val := rfl

theorem conj_conj (l l' : V.L) (x : D.P.U) : V.conj l' (V.conj l x) = V.conj (l * l') x :=
  Subtype.ext (by simp [mul_assoc])

theorem conj_one (x : D.P.U) : V.conj 1 x = x := Subtype.ext (by simp)

theorem continuous_conj : Continuous fun q : V.L × D.P.U => V.conj q.1 q.2 := by
  apply Continuous.subtype_mk
  have hi : Continuous fun q : V.L × D.P.U => D.P.i q.1.val :=
    D.P.i.continuous.comp (continuous_subtype_val.comp continuous_fst)
  exact (hi.inv.mul (continuous_subtype_val.comp continuous_snd)).mul hi

/-- The compact Levi subgroup acts on the radical by automorphisms preserving its Haar
measure: the images of a compact neighbourhood of the identity under the compact group
form an invariant compact set of finite positive measure. -/
theorem measurePreserving_conj [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (l : V.L) :
    MeasurePreserving (V.conj l) D.P.du D.P.du := by
  let : SecondCountableTopology D.P.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace D.P.U := D.P.closed.locallyCompactSpace
  let : CompactSpace V.L := isCompact_iff_compactSpace.mp V.compact
  obtain ⟨W, hW, hW1⟩ := exists_compact_mem_nhds (1 : D.P.U)
  set S := (fun q : V.L × D.P.U => V.conj q.1 q.2) '' (Set.univ ×ˢ W) with hSdef
  have hSc : IsCompact S := (isCompact_univ.prod hW).image V.continuous_conj
  have hWS : W ⊆ S := fun x hx => ⟨(1, x), ⟨Set.mem_univ _, hx⟩, V.conj_one x⟩
  have hS : V.conj l ⁻¹' S = S := by
    ext x
    constructor
    · rintro ⟨⟨l', y⟩, ⟨-, hy⟩, hxy⟩
      refine ⟨(l' * l⁻¹, y), ⟨Set.mem_univ _, hy⟩, ?_⟩
      simp only at hxy ⊢
      rw [← V.conj_conj, hxy, V.conj_conj, mul_inv_cancel, V.conj_one]
    · rintro ⟨⟨l', y⟩, ⟨-, hy⟩, rfl⟩
      exact ⟨(l' * l, y), ⟨Set.mem_univ _, hy⟩, (V.conj_conj l' l y).symm⟩
  refine ⟨(map_continuous (V.conj l)).measurable, ?_⟩
  exact map_eq_self_of_preimage_eq D.P.du (V.conj l) hSc.isClosed.measurableSet hS
    (ne_of_gt (lt_of_lt_of_le (Measure.measure_pos_of_mem_nhds D.P.du hW1) (measure_mono hWS)))
    hSc.measure_lt_top.ne

end LeviAverage

/-- The joint parametrization by the compact Levi average, the Levi quotient and the
radical pushes forward to the full parabolic product; the ambient quotient and the
reference marginal follow by composition. -/
theorem raoQuotient : RaoQuotientStatement.{u, v, w, z, t, m, n} := by
  intro G _ _ _ _ _ _ _ _ X _ M _ _ _ _ _ _ _ _ Y _ B C A H D E _ J _ N _ dy _ ν _ dn _ V ρ
  let : SecondCountableTopology D.P.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology D.P.K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology V.L := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace D.P.U := D.P.closed.locallyCompactSpace
  let : CompactSpace D.P.K := isCompact_iff_compactSpace.mp D.P.compact
  let : SecondCountableTopology (LeftQuotient A) :=
    (leftQuotient_isOpenQuotientMap A).secondCountableTopology
  let : LocallyCompactSpace (LeftQuotient A) := leftQuotient_locallyCompactSpace A
  let κ : V.L → D.P.K := fun l => ⟨D.P.i l.val, V.inside l⟩
  have hκ : Continuous κ := (D.P.i.continuous.comp continuous_subtype_val).subtype_mk _
  have hfib : Continuous fun q : V.L × (D.P.K × D.P.U) =>
      (V.conj q.1 q.2.2, (κ q.1)⁻¹ * q.2.1) :=
    (V.continuous_conj.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).prodMk
      ((hκ.comp continuous_fst).inv.mul (continuous_fst.comp continuous_snd))
  have hskew : MeasurePreserving
      (fun p : (V.L × E) × (D.P.K × D.P.U) =>
        (leftQuotientMap A (V.r p.1.2 * p.1.1.val), (V.conj p.1.1 p.2.2, (κ p.1.1)⁻¹ * p.2.1)))
      ((V.dl.prod ν).prod (D.P.dk.prod D.P.du)) (D.l.ν.prod (D.P.du.prod D.P.dk)) := by
    refine (V.levi.comp Measure.measurePreserving_swap).skew_product
      (g := fun (p : V.L × E) (q : D.P.K × D.P.U) => (V.conj p.1 q.2, (κ p.1)⁻¹ * q.1)) ?_ (ae_of_all _ fun p => ?_)
    · exact hfib.measurable.comp (measurable_fst.fst.prodMk measurable_snd)
    · exact (((V.measurePreserving_conj p.1).prod
        (measurePreserving_mul_left D.P.dk (κ p.1)⁻¹)).comp Measure.measurePreserving_swap).map_eq
  have hpre : MeasurePreserving
      (fun p : J × (E × N) => ((V.l p.1, p.2.1), (V.k p.1, V.s p.2.2))) ρ
      ((V.dl.prod ν).prod (D.P.dk.prod D.P.du)) :=
    (measurePreserving_exchange V.dl D.P.dk ν D.P.du).comp
      (V.joint.prod ((MeasurePreserving.id ν).prod V.radical))
  have hsource : MeasurePreserving V.source ρ D.product := hskew.comp hpre
  have huk : Continuous D.P.uk := by unfold ParabolicChart.uk; fun_prop
  have hq : Continuous D.quotient := continuous_quotientProductMap A H D.P.i D.P.uk huk _
  have hquot : MeasurePreserving D.quotient D.product D.r.ν :=
    ⟨hq.measurable, (D.P.quotientMeasure D.dg D.dm D.iwasawa A H D.l D.r D.e D.he D.hp).symm⟩
  have hpoint : ∀ p, D.quotient (V.source p) = V.quotient p := by
    rintro ⟨y, x, e⟩
    show leftQuotientMap H (D.P.i (V.r x * (V.l y).val) *
        ((V.conj (V.l y) (V.s e)).val * ((κ (V.l y))⁻¹ * V.k y).val)) =
      leftQuotientMap H (D.P.i (V.r x) * (V.s e).val * (V.k y).val)
    congr 1
    simp [κ, mul_assoc]
  have hdrop : MeasurePreserving (fun s : D.Source => (s.1, s.2.1)) D.product D.marginal := by
    have hfst : MeasurePreserving Prod.fst ((D.l.ν.prod D.P.du).prod D.P.dk) D.marginal :=
      ⟨measurable_fst, Measure.map_fst_prod⟩
    exact hfst.comp ((measurePreserving_prodAssoc D.l.ν D.P.du D.P.dk).symm
      MeasurableEquiv.prodAssoc)
  refine ⟨hsource, hpoint, ?_, hdrop.comp hsource⟩
  have h : V.quotient = D.quotient ∘ V.source := funext fun p => (hpoint p).symm
  rw [h]
  exact hquot.comp hsource

end Langlands.Endoscopy.Weighted.Unramified
