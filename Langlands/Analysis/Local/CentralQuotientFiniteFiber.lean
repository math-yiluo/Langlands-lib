import Langlands.Analysis.Local.NormalSubgroupHaarModulus
import Langlands.Analysis.Local.QuotientFiniteFiber
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup

/-! # Haar normalization of the projection from a central quotient -/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory MeasureTheory.Measure Set _root_.Topology
open scoped CompactlySupported ENNReal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The map from the actual central quotient group to a left coset space. -/
def centralQuotientProjection {H : Subgroup G} (hle : Subgroup.center G ≤ H) :
    G ⧸ Subgroup.center G → LeftQuotient H :=
  leftQuotientProjection hle ∘ (normalLeftQuotientHomeomorph (Subgroup.center G)).symm

omit [IsTopologicalGroup G] in
@[simp]
theorem centralQuotientProjection_mk {H : Subgroup G} (hle : Subgroup.center G ≤ H) (g : G) :
    centralQuotientProjection hle (g : G ⧸ Subgroup.center G) = leftQuotientMap H g := rfl

variable [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem isClosed_center : IsClosed (Subgroup.center G : Set G) := by
  have hset : (Subgroup.center G : Set G) = ⋂ g : G, {z | g * z = z * g} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_center_iff]
  rw [hset]
  exact isClosed_iInter fun g => isClosed_eq (continuous_const.mul continuous_id)
    (continuous_id.mul continuous_const)

private theorem isHaarMeasure_map_centralLeftQuotient
    [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
    [MeasurableSpace (LeftQuotient (Subgroup.center G))]
    [BorelSpace (LeftQuotient (Subgroup.center G))]
    [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
    {μG : Measure G} [μG.IsHaarMeasure] {μZ : Measure (Subgroup.center G)}
    [μZ.IsHaarMeasure] [μZ.Regular] [μZ.IsMulRightInvariant]
    {ν : Measure (LeftQuotient (Subgroup.center G))}
    (hν : IsCompatible (Subgroup.center G) μG μZ ν) :
    (ν.map (normalLeftQuotientHomeomorph (Subgroup.center G))).IsHaarMeasure := by
  let Z := Subgroup.center G
  let e := normalLeftQuotientHomeomorph Z
  let Q := G ⧸ Z
  let ρ : Measure Q := ν.map e
  have hZ : IsClosed (Z : Set G) := isClosed_center
  have : IsClosed (Z : Set G) := hZ
  have : LocallyCompactSpace Z := hZ.locallyCompactSpace
  have : ν.Regular := hν.regular
  have : ρ.Regular := Measure.Regular.map e
  have : NeZero ρ := ⟨(Measure.map_ne_zero_iff e.continuous.measurable.aemeasurable).2 hν.nonzero⟩
  have : ρ.IsMulLeftInvariant := by
    constructor
    intro k
    induction k using QuotientGroup.induction_on with
    | H g =>
      let T : Q ≃ₜ Q := Homeomorph.mulLeft (g : Q)
      change Measure.map T ρ = ρ
      have : (Measure.map T ρ).Regular := Measure.Regular.map T
      apply Measure.ext_of_integral_eq_on_compactlySupported
      intro φ
      let φL : C_c(LeftQuotient Z, ℝ) :=
        ⟨⟨φ ∘ e, φ.continuous.comp e.continuous⟩, φ.hasCompactSupport.comp_homeomorph e⟩
      obtain ⟨f, hf, _⟩ := realQuotientPositiveLifting Z hZ μZ φL
      have hφ (q : LeftQuotient Z) : quotientAverageReal Z μZ f q = φ (e q) := by
        induction q using Quotient.inductionOn with
        | h a => exact hf a
      let f' : G → ℝ := fun a => f (g * a)
      have hφT (q : LeftQuotient Z) : φ (T (e q)) = quotientAverageReal Z μZ f' q := by
        induction q using Quotient.inductionOn with
        | h a =>
          change φ (e (Quotient.mk _ (g * a))) = quotientAverageReal Z μZ f' (Quotient.mk _ a)
          rw [← hφ, quotientAverageReal_mk, quotientAverageReal_mk]
          congr 1
          funext z
          change f (z.val * (g * a)) = f (g * (z.val * a))
          rw [← mul_assoc, (Subgroup.mem_center_iff.mp z.property g).symm, mul_assoc]
      calc
        _ = ∫ q, φ (T q) ∂ρ := integral_map_equiv T.toMeasurableEquiv φ
        _ = ∫ q, φ (T (e q)) ∂ν := integral_map_equiv e.toMeasurableEquiv _
        _ = ∫ q, φ (e q) ∂ν := by
          simp_rw [hφT, ← hφ]
          rw [hν.integral_quotientAverageReal f' (f.continuous.comp (continuous_const.mul continuous_id))
            (f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft g)),
            hν.integral_quotientAverageReal f f.continuous f.hasCompactSupport]
          exact integral_mul_left_eq_self (μ := μG) f g
        _ = _ := (integral_map_equiv e.toMeasurableEquiv φ).symm
  exact { }

/-- If the ambient group has two-sided Haar measure, every Haar measure on its
central quotient is right invariant. -/
theorem centralQuotientHaar_isMulRightInvariant [SecondCountableTopology G]
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
    (ρ : Measure (G ⧸ Subgroup.center G)) [ρ.IsHaarMeasure] : ρ.IsMulRightInvariant := by
  let Z := Subgroup.center G
  let Q := G ⧸ Z
  have hZ : IsClosed (Z : Set G) := isClosed_center
  have : LocallyCompactSpace Z := hZ.locallyCompactSpace
  let : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  let : MeasurableSpace (LeftQuotient Z) := borel _
  have : BorelSpace (LeftQuotient Z) := ⟨rfl⟩
  have : SecondCountableTopology Z := IsEmbedding.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace Q := QuotientGroup.isOpenQuotientMap_mk.locallyCompactSpace
  have : SecondCountableTopology Q := QuotientGroup.isOpenQuotientMap_mk.secondCountableTopology
  let μZ : Measure Z := Measure.haar
  have : μZ.IsMulRightInvariant := by
    constructor
    intro z
    rw [show (fun a : Z => a * z) = (fun a : Z => z * a) from
      funext fun a => Subtype.ext (Subgroup.mem_center_iff.mp z.property a.val),
      map_mul_left_eq_self]
  obtain ⟨νZ, hνZ⟩ := compatibleMeasureExists Z hZ μG μZ
  let e := normalLeftQuotientHomeomorph Z
  let τ : Measure Q := νZ.map e
  have : τ.IsHaarMeasure := isHaarMeasure_map_centralLeftQuotient hνZ
  have : τ.IsMulRightInvariant := by
    constructor
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      let E := Homeomorph.mulRight (QuotientGroup.mk g : Q)
      change (νZ.map e).map E = νZ.map e
      have he (z : LeftQuotient Z) : E (e z) = e (rightTranslate Z g z) := by
        induction z using Quotient.inductionOn
        rfl
      rw [map_map E.continuous.measurable e.continuous.measurable,
        show (E : Q → Q) ∘ e = e ∘ rightTranslate Z g from funext he,
        ← map_map e.continuous.measurable (rightTranslate Z g).continuous.measurable,
        (hνZ.right_invariant g).map_eq]
  rw [Measure.isMulLeftInvariant_eq_smul ρ τ]
  infer_instance

/-- If the relative quotient of `H` by the center is compact, the Haar measure
of the central quotient group can be normalized to project to the supplied
compatible measure on the left coset space of `H`. -/
def CentralQuotientFiniteFiberStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (H : Subgroup G) (_hH : IsClosed (H : Set G)) [MeasurableSpace H] [BorelSpace H]
    (hle : Subgroup.center G ≤ H)
    (_hcomp : IsCompact (univ : Set (LeftQuotient ((Subgroup.center G).subgroupOf H))))
    (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular] [μG.IsMulRightInvariant]
    (μH : Measure H) [μH.IsHaarMeasure] [μH.Regular] [μH.IsMulRightInvariant]
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    (ν : Measure (LeftQuotient H)), IsCompatible H μG μH ν →
    ∀ [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)],
      ∃ ρ : Measure (G ⧸ Subgroup.center G), ρ.IsHaarMeasure ∧
        MeasurePreserving (centralQuotientProjection hle) ρ ν

theorem centralQuotientFiniteFiber : CentralQuotientFiniteFiberStatement.{u} := by
  intro G _ _ _ _ _ _ _ _ H hH _ _ hle hcomp μG _ _ _ μH _ _ _ _ _ ν hν _ _
  let Z := Subgroup.center G
  let R := Z.subgroupOf H
  let Q := G ⧸ Z
  have hZ : IsClosed (Z : Set G) := isClosed_center
  have hR : IsClosed (R : Set H) := hZ.preimage continuous_subtype_val
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : LocallyCompactSpace Z := hZ.locallyCompactSpace
  have : LocallyCompactSpace R := hR.locallyCompactSpace
  let : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  let : MeasurableSpace R := borel R
  have : BorelSpace R := ⟨rfl⟩
  let : MeasurableSpace (LeftQuotient Z) := borel _
  have : BorelSpace (LeftQuotient Z) := ⟨rfl⟩
  let : MeasurableSpace (LeftQuotient R) := borel _
  have : BorelSpace (LeftQuotient R) := ⟨rfl⟩
  let μZ : Measure Z := Measure.haar
  have : μZ.IsMulRightInvariant := by
    constructor
    intro z
    rw [show (fun a : Z => a * z) = (fun a => z * a) from
      funext fun a => Subtype.ext (Subgroup.mem_center_iff.mp z.property a.val),
      map_mul_left_eq_self]
  let eR := Subgroup.subgroupOfContinuousMulEquivOfLe hle
  let μR := μZ.map eR.symm
  have : μR.Regular := Measure.Regular.map eR.symm.toHomeomorph
  have : μR.IsHaarMeasure := eR.symm.isHaarMeasure_map μZ
  have : μR.IsMulRightInvariant := isMulRightInvariant_map eR.symm μZ
  have hμR : MeasurePreserving (Subgroup.subgroupOfEquivOfLe hle) μR μZ := by
    refine ⟨eR.continuous.measurable, ?_⟩
    exact eR.toHomeomorph.toMeasurableEquiv.map_map_symm
  obtain ⟨νZ, hνZ⟩ := compatibleMeasureExists Z hZ μG μZ
  obtain ⟨νR, hνR⟩ := compatibleMeasureExists R hR μH μR
  have : νR.Regular := hνR.regular
  let c := νR univ
  have hc0 : c ≠ 0 := Measure.measure_univ_ne_zero.mpr hνR.nonzero
  have hcT : c ≠ ⊤ := hcomp.measure_lt_top.ne
  let e := normalLeftQuotientHomeomorph Z
  let ρ : Measure Q := νZ.map e
  have : ρ.IsHaarMeasure := isHaarMeasure_map_centralLeftQuotient hνZ
  have hp : Measurable (centralQuotientProjection hle) :=
    ((continuous_leftQuotientProjection hle).comp e.symm.continuous).measurable
  have hpmap : ρ.map (centralQuotientProjection hle) = c • ν := by
    rw [Measure.map_map hp e.continuous.measurable]
    have h : centralQuotientProjection hle ∘ e = leftQuotientProjection hle := by
      funext q
      exact congrArg (leftQuotientProjection hle) (e.symm_apply_apply q)
    rw [h]
    exact IsCompatible.map_leftQuotientProjection hle hH hZ hμR hν hνZ hνR hcT
  let ρ' := c⁻¹ • ρ
  have : ρ'.IsHaarMeasure := IsHaarMeasure.smul ρ (ENNReal.inv_ne_zero.mpr hcT)
    (ENNReal.inv_ne_top.mpr hc0)
  refine ⟨ρ', inferInstance, ⟨hp, ?_⟩⟩
  change (c⁻¹ • ρ).map (centralQuotientProjection hle) = ν
  rw [Measure.map_smul _ hp.aemeasurable, hpmap, smul_smul, ENNReal.inv_mul_cancel hc0 hcT, one_smul]

end Langlands.QuotientIntegration
