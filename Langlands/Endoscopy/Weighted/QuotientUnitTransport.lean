import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Analysis.Local.QuotientFiberMass

/-! # Transport of compatible quotient measures normalized on a unit subgroup -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open MeasureTheory QuotientIntegration
open scoped ENNReal

variable {G J : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    (e : G ≃ₜ* J) {H : Subgroup G} {T : Subgroup J}
    (he : ∀ g, e g ∈ T ↔ g ∈ H)

/-- The induced map of left quotients, keeping the given representatives. -/
def unitQuotientEquiv (he : ∀ g, e g ∈ T ↔ g ∈ H) : LeftQuotient H ≃ₜ LeftQuotient T :=
  Homeomorph.Quotient.congr e.toHomeomorph (by
    intro x y
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change y * x⁻¹ ∈ _ ↔ e y * (e x)⁻¹ ∈ _
    rw [← map_inv, ← map_mul, he])

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace J] [BorelSpace J]
    [LocallyCompactSpace J] [SecondCountableTopology J]

/-- A single common multiplier can specify both Haar normalizations, even
when the individual unit masses are given only by a product formula. -/
theorem map_haar_of_unit_mul (dg : Measure G) (dj : Measure J)
    [dg.IsHaarMeasure] [dj.IsHaarMeasure] (s : Set J) (hs : MeasurableSet s) (c : ℝ≥0∞)
    (hg : dg (e ⁻¹' s) * c = 1) (hj : dj s * c = 1) : dg.map e = dj := by
  have : (dg.map e).IsHaarMeasure := e.isHaarMeasure_map dg
  have h := Measure.isMulLeftInvariant_eq_smul (dg.map e) dj
  have hw : dg.map e s * c = 1 := by
    rw [Measure.map_apply (show Measurable (e : G → J) from e.continuous.measurable) hs, hg]
  rw [h, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_assoc, hj, mul_one] at hw
  rw [h, ENNReal.coe_eq_one.mp hw, one_smul]

variable [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]

/-- Transport along a map of groups identifying their open units. Both
ambient measures give mass one to the unit, and each stabilizer unit mass
times the same quotient mass is one. -/
theorem unitQuotientEquiv_preserves (hT : IsClosed (T : Set J))
    {dg : Measure G} {dj : Measure J} [dg.IsHaarMeasure] [dj.IsHaarMeasure]
    {dh : Measure H} {dt : Measure T} [dh.IsHaarMeasure] [dt.IsHaarMeasure]
    [dh.IsMulRightInvariant] [dt.IsMulRightInvariant]
    {q : Measure (LeftQuotient H)} {r : Measure (LeftQuotient T)}
    (hq : IsCompatible H dg dh q) (hr : IsCompatible T dj dt r)
    (K : Set G) (U : Set J) (hu : IsOpen U) (heU : e ⁻¹' U = K)
    (dgK : dg K = 1) (djU : dj U = 1) (c : ℝ≥0∞)
    (dhK : dh (Subtype.val ⁻¹' K) * c = 1) (dtU : dt (Subtype.val ⁻¹' U) * c = 1) :
    MeasurePreserving (unitQuotientEquiv e he) q r := by
  let E := subgroupContinuousMulEquiv e H T he
  have : LocallyCompactSpace T := hT.locallyCompactSpace
  have : SecondCountableTopology T := Topology.IsInducing.subtypeVal.secondCountableTopology
  have h₁ := map_haar_of_unit_mul e dg dj U hu.measurableSet 1
    (by rw [heU, dgK, one_mul]) (by rw [djU, one_mul])
  have h₂ : dh.map E = dt := by
    refine map_haar_of_unit_mul E dh dt _ (hu.preimage continuous_subtype_val).measurableSet c ?_ dtU
    rw [← heU] at dhK
    exact dhK
  have h := isCompatible_map_equiv e H T E (fun _ => rfl) (unitQuotientEquiv e he)
    (fun _ => rfl) dg dh q hq
  simp only [h₁, h₂] at h
  exact ⟨(unitQuotientEquiv e he).continuous.measurable, h.unique hT hr⟩

/-- The common multiplier in a Levi descent is the original quotient mass
of the image of the open unit. The subgroup measure need only push forward
to the measure entering that quotient. -/
theorem unit_mass_mul_quotient {X : Type*} [MeasurableSpace X] [T2Space J] (hT : IsClosed (T : Set J))
    {dj : Measure J} [dj.IsHaarMeasure] {dt : Measure T} [dt.IsHaarMeasure]
    [dt.IsMulRightInvariant] {r : Measure (LeftQuotient T)}
    (hr : IsCompatible T dj dt r) (U : Subgroup J) (hu : IsOpen (U : Set J))
    (djU : dj (U : Set J) = 1) (d : Measure X) (f : X → T) (hf : Measurable f)
    (hd : dt = d.map f) :
    d ((fun h => (f h).val) ⁻¹' (U : Set J)) *
      r (leftQuotientMap T '' (U : Set J)) = 1 := by
  have h := hr.measure_openSubgroup_eq_mul hT ⟨U, hu⟩
  change dj (U : Set J) = dt (Subtype.val ⁻¹' (U : Set J)) * _ at h
  rw [djU, hd, Measure.map_apply hf (hu.preimage continuous_subtype_val).measurableSet] at h
  exact h.symm

end Langlands.Endoscopy.Weighted
