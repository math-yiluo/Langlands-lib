import Langlands.Covering.KazhdanPatterson.KPRankTwoLiftedOrbitKernel
import Langlands.Analysis.Local.QuotientConjugateProof

noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped Classical CompactlySupported
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

omit [SecondCountableTopology G] [μ.IsMulRightInvariant] in
theorem integral_zero_of_centralizing_translation (L : Subgroup G) [DiscreteTopology L]
    [MeasurableSpace (LeftQuotient L)] [BorelSpace (LeftQuotient L)]
    {ν : Measure (LeftQuotient L)} (hν : IsCompatible L μ Measure.count ν)
    {a : G} (ha : ∀ l : L, Commute a l.val) {c : ℂ} (hc : c ≠ 1)
    (f : LeftQuotient L → ℂ) (hf : ∀ g, f (leftQuotientMap L (a * g)) = c * f (leftQuotientMap L g)) :
    ∫ q, f q ∂ν = 0 := by
  have : (Measure.count : Measure L).IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete
      toIsMulLeftInvariant := inferInstance
      open_pos := fun _ _ hU => Measure.count_ne_zero hU }
  have he (l : L) : (ContinuousMulEquiv.refl L l).val = a * l.val * a⁻¹ := by
    rw [(ha l).eq, mul_inv_cancel_right]; rfl
  obtain ⟨q,hq,_,hm⟩ := conjugateMeasure G L L Subgroup.isClosed_of_discreteTopology a
    (ContinuousMulEquiv.refl L) he μ Measure.count Measure.count (MeasurePreserving.id _) ν hν
  have heq : (fun x => f (q x)) = fun x => c * f x := by
    funext x
    obtain ⟨g,rfl⟩ := Quotient.exists_rep x
    rw [hq]
    exact hf g
  have hi := (hm ν hν).integral_comp q.toMeasurableEquiv.measurableEmbedding f
  rw [heq,integral_const_mul] at hi
  exact (mul_eq_zero.mp (show (c - 1) * (∫ q, f q ∂ν) = 0 by
    rw [sub_mul,one_mul,hi,sub_self])).resolve_left (sub_ne_zero.mpr hc)

variable {Γ Z : Subgroup G} [mΓ : MeasurableSpace (LeftQuotient Γ)] [bΓ : BorelSpace (LeftQuotient Γ)]
    {ν : Measure (LeftQuotient Γ)}

/-- Cut off a function of the conjugator on a window in the rational quotient. -/
def cutoffConjugator (Γ : Subgroup G) (C : Set (LeftQuotient Γ)) (v : G → ℂ) : G → ℂ :=
  (leftQuotientMap Γ ⁻¹' C).indicator v

private theorem integral_cutoff_periodization_zero {L : Subgroup G} (hle : L ≤ Γ)
    (hΓ : IsDiscrete (Γ : Set G)) (hν : IsCompatible Γ μ Measure.count ν)
    {C : Set (LeftQuotient Γ)} (hC : IsCompact C) {v : G → ℂ} (hv : Continuous v)
    (hinv : ∀ l ∈ L, ∀ g, v (l * g) = v g) {M : ℝ} (hb : ∀ g, ‖v g‖ ≤ M)
    {T : Set (LeftQuotient L)} (hT : IsCompact T)
    (hs : ∀ g, leftQuotientMap Γ g ∈ C → v g ≠ 0 → leftQuotientMap L g ∈ T)
    {a : G} (ha : ∀ l : L, Commute a l.val) {c : ℂ} (hc : c ≠ 1)
    (he : ∀ g, cutoffConjugator Γ C v (a * g) = c * cutoffConjugator Γ C v g) :
    ∫ q in C, LeftCosetSpace.periodization L Γ v q ∂ν = 0 := by
  let : PolishSpace G := polishSpace_of_locallyCompact_group G
  have hL := hΓ.mono hle
  have eΓ := bΓ.measurable_eq.trans (LeftCosetSpace.discreteQuotientBorelSpace Γ hΓ).measurable_eq.symm
  subst mΓ
  have := LeftCosetSpace.isFiniteMeasureOnCompacts_count Γ hΓ
  have : (Measure.count : Measure Γ).IsOpenPosMeasure := ⟨fun _ _ h => Measure.count_ne_zero h⟩
  have e₁ := hν.unique (Γ.isClosed_of_isDiscrete hΓ)
    (LeftCosetSpace.discreteQuotientMeasure_isCompatible Γ hΓ μ (NeZero.ne _))
  subst ν
  let : T2Space (LeftQuotient Γ) := leftQuotient_t2Space _ (Γ.isClosed_of_isDiscrete hΓ)
  let : DiscreteTopology L := SetLike.isDiscrete_iff_discreteTopology.mp hL
  let νL := LeftCosetSpace.discreteQuotientMeasure L hL μ
  have hνL := LeftCosetSpace.discreteQuotientMeasure_isCompatible L hL μ (NeZero.ne _)
  have := hνL.regular
  let V := cutoffConjugator Γ C v
  have hV : Measurable V := hv.measurable.indicator
    (hC.measurableSet.preimage (LeftCosetSpace.continuous_mk Γ).measurable)
  have hi : ∀ l ∈ L, ∀ g, V (l * g) = V g := by
    intro l hl g
    have hq : leftQuotientMap Γ (l * g) = leftQuotientMap Γ g :=
      LeftCosetSpace.mk_subgroup_mul Γ ⟨l,hle hl⟩ g
    simp only [V,cutoffConjugator,Set.indicator,Set.mem_preimage,hq,hinv l hl]
  let f := descend L V (fun l => hi l.val l.property)
  have hf : Measurable f := (measurable_quotient_iff L (L.isClosed_of_isDiscrete hL) _).mpr hV
  have heq : (fun q : LeftQuotient L => V q.out) = f :=
    funext fun q => congrArg f (Quotient.out_eq q)
  have hsupp : Function.support f ⊆ T := by
    intro q hq
    obtain ⟨g,rfl⟩ := Quotient.exists_rep q
    change cutoffConjugator Γ C v g ≠ 0 at hq
    have hg : g ∈ leftQuotientMap Γ ⁻¹' C := by
      by_contra h
      exact hq (indicator_of_notMem h _)
    exact hs g hg (by rwa [cutoffConjugator,indicator_of_mem hg] at hq)
  have hInt : Integrable f νL := by
    apply (integrableOn_iff_integrable_of_support_subset hsupp).mp
    apply Measure.integrableOn_of_bounded hT.measure_lt_top.ne hf.aestronglyMeasurable (M := M)
    refine Filter.Eventually.of_forall fun q => ?_
    obtain ⟨g,rfl⟩ := Quotient.exists_rep q
    change ‖(leftQuotientMap Γ ⁻¹' C).indicator v g‖ ≤ M
    by_cases hg : g ∈ leftQuotientMap Γ ⁻¹' C
    · rw [indicator_of_mem hg]; exact hb g
    · rw [indicator_of_notMem hg, norm_zero]; exact (norm_nonneg _).trans (hb g)
  have hper : LeftCosetSpace.periodization L Γ V = C.indicator (LeftCosetSpace.periodization L Γ v) := by
    funext q
    have hmk (l : Γ) : leftQuotientMap Γ (l.val * q.out) = q :=
      (LeftCosetSpace.mk_subgroup_mul Γ l _).trans (Quotient.out_eq _)
    unfold LeftCosetSpace.periodization V cutoffConjugator
    by_cases hq : q ∈ C
    · simp only [Set.indicator,Set.mem_preimage,hmk,ite_eq_left hq]
    · simp only [Set.indicator,Set.mem_preimage,hmk,ite_eq_right hq,tsum_zero]
  have hu := (LeftCosetSpace.integral_periodization_eq L Γ hle hΓ μ hV hi (by rw [heq]; exact hInt)).2
  rw [heq,hper,integral_indicator hC.measurableSet] at hu
  exact hu.trans (integral_zero_of_centralizing_translation L hνL ha hc f he)

/-- A projected class period vanishes if a centralizer translation preserves the
window on the support and acts on the lifted conjugation test by a nontrivial factor. -/
theorem projectedClassPeriod_zero_of_translation {A E : Type*} [Group A] [Group E]
    [TopologicalSpace E] [IsTopologicalGroup E]
    {p : E →* G} (ho : IsOpenQuotientMap p) (hz : p.ker ≤ Subgroup.center E)
    {σ : A →* E} {ι : A →* G} (hi : Function.Injective ι) (hΓ : ι.range = Γ)
    (hp : ∀ x, p (σ x) = ι x) (hd : IsDiscrete (Γ : Set G)) (hν : IsCompatible Γ μ Measure.count ν)
    (δ : A) (hZ : ∀ g, g ∈ Z ↔ g⁻¹ * ι δ * g = ι δ) (u : C_c(E, ℂ))
    {C : Set (LeftQuotient Γ)} (hC : IsCompact C)
    {a : G} (ha : ∀ l : (Γ ⊓ Z : Subgroup G), Commute a l.val) {c : ℂ} (hc : c ≠ 1)
    (he : ∀ g, u (liftedConjugate p ho.surjective (σ δ) (a * g)) =
      c * u (liftedConjugate p ho.surjective (σ δ) g))
    (hw : ∀ g, g⁻¹ * ι δ * g ∈ p '' tsupport u →
      (leftQuotientMap Γ (a * g) ∈ C ↔ leftQuotientMap Γ g ∈ C)) :
    projectedClassPeriod Γ p ho.surjective σ ν u C (ConjClasses.mk δ) = 0 := by
  let S := p '' tsupport u
  let v := u ∘ liftedConjugate p ho.surjective (σ δ)
  have hS : IsCompact S := u.hasCompactSupport.image ho.continuous
  have hvS (g : G) (hg : v g ≠ 0) : g⁻¹ * ι δ * g ∈ S :=
    ⟨_,subset_tsupport u hg,by rw [projection_liftedConjugate,hp]⟩
  obtain ⟨b,hb,_,hbc,_⟩ := exists_continuous_one_zero_of_isCompact hS isClosed_empty (disjoint_empty S)
  let k : C_c(G, ℂ) := ⟨⟨fun x => (b x : ℂ), Complex.continuous_ofReal.comp b.continuous⟩,
    hbc.comp_left Complex.ofReal_zero⟩
  let f := descend Z (fun g => k (g⁻¹ * ι δ * g)) (fun z g => by
    rw [mul_inv_rev,mul_assoc g⁻¹, mul_assoc g⁻¹, ← mul_assoc (z.val⁻¹ * ι δ),
      (hZ _).mp z.property, ← mul_assoc])
  let x : Γ := ⟨ι δ, hΓ ▸ (show ι δ ∈ ι.range from ⟨_,rfl⟩)⟩
  obtain ⟨T,hT,hsub⟩ := compact_cutoffOrbit_support Γ Z hd x hZ k (f := f) (fun _ => rfl) hC
  unfold projectedClassPeriod
  rw [projectedClassKernel_eq_periodization ho.surjective hz hi hΓ hp Z δ hZ]
  refine integral_cutoff_periodization_zero (L := Γ ⊓ Z) inf_le_left hd hν hC
    (u.continuous.comp (continuous_liftedConjugate ho.surjective hz ho (σ δ)))
    (fun l hl g => congrArg u (liftedConjugate_rational_mul ho.surjective hz hi hΓ hp Z δ hZ l hl g))
    (fun _ => u.toBoundedContinuousFunction.norm_coe_le_norm _) hT ?_ ha hc ?_
  · intro g hg hv
    apply hsub
    change cutoffOrbit Γ Z C f (leftQuotientMap (Γ ⊓ Z) g) ≠ 0
    rw [cutoffOrbit_mk,indicator_of_mem hg]
    change (b (g⁻¹ * ι δ * g) : ℂ) ≠ 0
    rw [show b (g⁻¹ * ι δ * g) = 1 from hb (hvS g hv), Complex.ofReal_one]
    exact one_ne_zero
  intro g
  have h : v (a * g) = c * v g := he g
  change cutoffConjugator Γ C v (a * g) = c * cutoffConjugator Γ C v g
  by_cases hg : v g = 0
  · simp only [cutoffConjugator,Set.indicator,h,hg,mul_zero,ite_self]
  simp only [cutoffConjugator,Set.indicator,Set.mem_preimage,h,hw g (hvS g hg)]
  split <;> simp

end Langlands.KazhdanPatterson.RankTwoMoments
