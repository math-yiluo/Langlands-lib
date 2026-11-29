import Langlands.Analysis.Local.CentralQuotientFiniteFiber
import Langlands.Group.GL.LeviCentralQuotientMeasure
import Langlands.HarmonicAnalysis.UnitConjugation.RelativeCutoffFiberBound

/-! # Comparing a central quotient cutoff integral with an orbital integral -/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory Set
open scoped ENNReal NNReal

universe u

variable {A : Type u} [NormedRing A]
  [LocallyCompactSpace Aˣ] [SecondCountableTopology Aˣ]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]

/-- The positive integral on a translated central quotient cutoff is bounded
by a relative cutoff mass times the compatible left quotient integral. -/
def CentralQuotientCutoffIntegralStatement (A : Type u) [NormedRing A]
    [LocallyCompactSpace Aˣ] [SecondCountableTopology Aˣ]
    [MeasurableSpace Aˣ] [BorelSpace Aˣ] : Prop :=
  ∀ (H : Subgroup Aˣ), IsClosed (H : Set Aˣ) →
    let Z := Subgroup.center Aˣ
    let R := Z.subgroupOf H
    let Q := Aˣ ⧸ Z
    ∀ (hle : Z ≤ H)
      [MeasurableSpace H] [BorelSpace H] [MeasurableSpace (LeftQuotient H)]
      [BorelSpace (LeftQuotient H)] [MeasurableSpace Q] [BorelSpace Q]
      [MeasurableSpace (LeftQuotient R)] [BorelSpace (LeftQuotient R)]
      (μG : Measure Aˣ) [μG.IsHaarMeasure] [μG.Regular] [μG.IsMulRightInvariant]
      (μH : Measure H) [μH.IsHaarMeasure] [μH.Regular] [μH.IsMulRightInvariant]
      (νH : Measure (LeftQuotient H)), IsCompatible H μG μH νH →
    ∀ (νQ : Measure Q) [νQ.IsHaarMeasure],
    ∃ (c : ℝ≥0) (νR : Measure (LeftQuotient R)),
      νR.Regular ∧ (∀ h : H, MeasurePreserving (rightTranslate R h) νR νR) ∧
      ∀ (F : LeftQuotient H → ℝ≥0∞), Measurable F →
      ∀ (r : ℝ), 1 ≤ r → ∀ (S : Set Q), MeasurableSet S →
        S ⊆ QuotientGroup.mk '' unitNormCutoff r → ∀ (w : Aˣ),
        (∫⁻ q in S, F (centralQuotientProjection hle ((q * (w : Q))⁻¹)) ∂νQ) ≤
          ((c : ℝ≥0∞) * νR (relativeCentralQuotientMap H ⁻¹'
            (QuotientGroup.mk '' unitNormCutoff ((r * Langlands.Archimedean.unitHeight w) ^ 2)))) *
            ∫⁻ q, F q ∂νH

set_option maxHeartbeats 800000 in
theorem centralQuotientCutoffIntegral : CentralQuotientCutoffIntegralStatement A := by
  classical
  intro H hH Z R Q hle _ _ _ _ _ _ _ _ μG _ _ _ μH _ _ _ νH hνH νQ _
  have hZ : IsClosed (Z : Set Aˣ) := by
    have hEq : (Z : Set Aˣ) = ⋂ g : Aˣ, {z | g * z = z * g} := by
      ext z
      simp only [Z, mem_iInter, mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_center_iff]
    rw [hEq]
    exact isClosed_iInter fun g => isClosed_eq (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const)
  have hR : IsClosed (R : Set H) := hZ.preimage continuous_subtype_val
  let : IsClosed (Z : Set Aˣ) := hZ
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : LocallyCompactSpace Z := hZ.locallyCompactSpace
  let : LocallyCompactSpace R := hR.locallyCompactSpace
  let : SecondCountableTopology H := _root_.Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  let : MeasurableSpace R := borel R
  let : BorelSpace R := ⟨rfl⟩
  let : MeasurableSpace (LeftQuotient Z) := borel _
  let : BorelSpace (LeftQuotient Z) := ⟨rfl⟩
  let μZ : Measure Z := Measure.haar
  have : μZ.IsMulRightInvariant := by
    constructor
    intro z
    rw [show (· * z) = (z * ·) from funext fun x : Z =>
      Subtype.ext (Subgroup.mem_center_iff.mp z.property x.val), map_mul_left_eq_self]
  let eR := Subgroup.subgroupOfContinuousMulEquivOfLe hle
  let μR := μZ.map eR.symm
  have : μR.Regular := Measure.Regular.map eR.symm.toHomeomorph
  have : μR.IsHaarMeasure := eR.symm.isHaarMeasure_map μZ
  have : μR.IsMulRightInvariant := isMulRightInvariant_map eR.symm μZ
  have hμR : MeasurePreserving (Subgroup.subgroupOfEquivOfLe hle) μR μZ :=
    ⟨eR.continuous.measurable, eR.toHomeomorph.toMeasurableEquiv.map_map_symm⟩
  obtain ⟨νZ, hνZ⟩ := compatibleMeasureExists Z hZ μG μZ
  obtain ⟨νR, hνR⟩ := compatibleMeasureExists R hR μH μR
  let e := normalLeftQuotientHomeomorph Z
  have htop : IsCompact (univ : Set (LeftQuotient (Z.subgroupOf Z))) := by
    let q₀ := leftQuotientMap (Z.subgroupOf Z) (1 : Z)
    have hEq : (univ : Set (LeftQuotient (Z.subgroupOf Z))) = {q₀} := by
      ext q
      induction q using Quotient.inductionOn with
      | h z =>
        refine ⟨fun _ => mem_singleton_iff.mpr ?_, fun _ => mem_univ _⟩
        apply Quotient.sound
        exact QuotientGroup.rightRel_apply.mpr (by rw [Subgroup.subgroupOf_self]; trivial)
    rw [hEq]
    exact isCompact_singleton
  obtain ⟨ρ, hρ, hp⟩ := centralQuotientFiniteFiber Z hZ le_rfl htop μG μZ νZ hνZ
  have heProj : centralQuotientProjection (le_rfl : Z ≤ Z) = e.symm := by
    funext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rfl
  rw [heProj] at hp
  have he : MeasurePreserving e νZ ρ :=
    MeasurePreserving.symm e.symm.toMeasurableEquiv hp
  have : ρ.IsMulRightInvariant := by
    constructor
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hEq : (· * (g : Q)) ∘ e = e ∘ rightTranslate Z g := by
      funext s
      induction s using Quotient.inductionOn with
      | h a => rfl
    rw [← he.map_eq, Measure.map_map (measurable_mul_const _) he.measurable, hEq,
      ← Measure.map_map he.measurable (hνZ.right_invariant g).measurable,
      (hνZ.right_invariant g).map_eq]
  have : ρ.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant ρ
  let c := Measure.haarScalarFactor νQ ρ
  have hScale : νQ = c • ρ := Measure.isMulLeftInvariant_eq_smul νQ ρ
  refine ⟨c, νR, hνR.regular, hνR.right_invariant, ?_⟩
  intro F hF r hr S hS hSub w
  let a : Q := w
  let shift : Q ≃ₜ Q := (Homeomorph.inv Q).trans (Homeomorph.mulRight a⁻¹)
  let T := e.trans shift
  have hT : MeasurePreserving T νZ ρ :=
    (measurePreserving_mul_right ρ a⁻¹).comp ((Measure.measurePreserving_inv ρ).comp he)
  let D := T ⁻¹' S
  have hD : MeasurableSet D := hS.preimage hT.measurable
  let f := D.indicator (F ∘ leftQuotientProjection hle)
  have hf : Measurable f :=
    (hF.comp (continuous_leftQuotientProjection hle).measurable).indicator hD
  let FQ (q : Q) := F (centralQuotientProjection hle ((q * a)⁻¹))
  have hFQ : Measurable FQ := hF.comp <|
    ((continuous_leftQuotientProjection hle).comp e.symm.continuous).measurable.comp
      (measurable_mul_const a).inv
  have hFT (z : LeftQuotient Z) : FQ (T z) = F (leftQuotientProjection hle z) := by
    have hEq : (T z * a)⁻¹ = e z := by
      change (((e z)⁻¹ * a⁻¹) * a)⁻¹ = e z
      rw [inv_mul_cancel_right, inv_inv]
    change F (centralQuotientProjection hle ((T z * a)⁻¹)) = _
    rw [hEq]
    exact congrArg (F ∘ leftQuotientProjection hle) (e.symm_apply_apply z)
  have hShift : shift ⁻¹' S ⊆ (QuotientGroup.mk '' unitNormCutoff (r * Langlands.Archimedean.unitHeight w) : Set Q) := by
    intro q hq
    obtain ⟨v, hv, hvq⟩ := hSub hq
    refine ⟨w⁻¹ * v⁻¹, ((unitSize_le_iff _).mp ?_).2, ?_⟩
    · refine (Langlands.Archimedean.unitHeight_mul_le _ _).trans ?_
      rw [Langlands.Archimedean.unitHeight_inv, Langlands.Archimedean.unitHeight_inv, mul_comm r]
      exact mul_le_mul_of_nonneg_left ((unitSize_le_iff v).2 ⟨hr, hv⟩)
        (zero_le_one.trans (Langlands.Archimedean.one_le_unitHeight w))
    · change (v : Q) = q⁻¹ * a⁻¹ at hvq
      change ((w⁻¹ * v⁻¹ : Aˣ) : Q) = q
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv, hvq,
        mul_inv_rev, inv_inv, inv_inv, inv_mul_cancel_left]
  let m := νR (relativeCentralQuotientMap H ⁻¹'
    (QuotientGroup.mk '' unitNormCutoff ((r * Langlands.Archimedean.unitHeight w) ^ 2) : Set Q))
  have hFiber (g : Aˣ) :
      (∫⁻ q, f (relativeLeftQuotientMap Z H g q) ∂νR) ≤ m * F (leftQuotientMap H g) := by
    let p := relativeLeftQuotientMap Z H g
    have hEq : (fun q => f (p q)) =
        (p ⁻¹' D).indicator (fun _ => F (leftQuotientMap H g)) := by
      funext q
      have hP : leftQuotientProjection hle (p q) = leftQuotientMap H g := by
        induction q using Quotient.inductionOn with
        | h h =>
          change leftQuotientProjection hle (leftQuotientMap Z (h.val * g)) = _
          rw [leftQuotientProjection_mk, leftQuotientMap_subgroup_mul H h]
      simp only [f, Set.indicator_apply, mem_preimage, Function.comp_apply, hP]
    have hpD : MeasurableSet (p ⁻¹' D) :=
      hD.preimage (continuous_relativeLeftQuotientMap Z H g).measurable
    rw [hEq, lintegral_indicator hpD, setLIntegral_const, mul_comm (F (leftQuotientMap H g))]
    apply mul_le_mul_left
    exact relativeCutoffFiberBound H νR hνR.right_invariant (r * Langlands.Archimedean.unitHeight w)
      (one_le_mul_of_one_le_of_one_le hr (Langlands.Archimedean.one_le_unitHeight w)) _ hShift g
  have hL : (∫⁻ z, f z ∂νZ) ≤ m * ∫⁻ q, F q ∂νH := by
    rw [← lintegral_const_mul m hF]
    exact nestedQuotientFiberBound hle μG μH μZ μR νH νZ νR
      hH hZ hμR hνH hνZ hνR f hf (fun q => m * F q) hFiber
  change (∫⁻ q in S, FQ q ∂νQ) ≤ ((c : ℝ≥0∞) * m) * ∫⁻ q, F q ∂νH
  rw [← lintegral_indicator hS, hScale, ← Measure.coe_nnreal_smul, lintegral_smul_measure,
    ← hT.lintegral_comp (hFQ.indicator hS)]
  have hEq : (fun z => S.indicator FQ (T z)) = f := by
    funext z
    simp only [f, D, Set.indicator_apply, mem_preimage, Function.comp_apply, hFT]
  rw [hEq, mul_assoc]
  exact mul_le_mul_right hL _

end Langlands.QuotientIntegration
