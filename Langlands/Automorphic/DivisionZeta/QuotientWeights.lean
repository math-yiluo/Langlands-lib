import Langlands.Automorphic.DivisionZeta.ScalarSplit
import Langlands.Global.DivisionAlgebraUnitsCompactQuotientProof
import Langlands.Global.RelativelyCompactFundamentalDomainProof

/-! # The norm-one transversal and Hilbert-space weights -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj Classical ENNReal TensorProduct

namespace Langlands.Automorphic.DivisionZeta

/- Under `Nontrivial A` the instance `Module.FaithfullyFlat.instOfNontrivialOfFree` would give a
second proof of `Module.Free F A`, and hence a second elaboration of the group scheme
`FiniteAlgebraUnits.groupScheme (Module.finBasis F A)`.  The two are definitionally equal, but the
group scheme is reducible and unifying them unfolds its construction; keep the instance path used
by the definitions of the statement module. -/
attribute [-instance] Module.FaithfullyFlat.instOfNontrivialOfFree

open Global GroupScheme CentralSimple AdelicGroupPoints RestrictionSplitCentre

variable (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A]
  [FiniteDimensional F A]

local notation "b" => Module.finBasis F A
local notation "G" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
local notation "P" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "Γ" => rationalNormOneSubgroup F G
local notation "Q" => CanonicalQuotient F G
local notation "μQ" => canonicalMeasure F G
local notation "CQ" => canonicalRationalSubgroup F G

/-- A relatively compact Borel domain for principal left translation on the norm-one group. -/
structure DivisionDomain where
  set : Set H
  measurableSet : MeasurableSet set
  compact_closure : IsCompact (closure set)
  fundamentalDomain : IsFundamentalDomain Γ set Measure.haar

variable {F A} in
/-- Haar measure restricted to the fundamental domain. -/
def DivisionDomain.measure (D : DivisionDomain F A) : Measure H := Measure.haar.restrict D.set

instance (D : DivisionDomain F A) : IsFiniteMeasure D.measure := by
  refine ⟨?_⟩
  rw [DivisionDomain.measure, Measure.restrict_apply_univ]
  exact (measure_mono subset_closure).trans_lt D.compact_closure.measure_lt_top

/-- The rational coefficient group is exactly the principal lattice in the norm-one group. -/
def rationalLatticeEquiv : RationalGroupPoints F G ≃* Γ :=
  MonoidHom.ofInjective (rationalNormOne_injective F G)

@[simp] theorem rationalLatticeEquiv_val (q : RationalGroupPoints F G) :
    ((rationalLatticeEquiv F A q : H) : P) = rational F G q := rfl

/-- The direct quotient map from norm-one representatives to the canonical automorphic space. -/
def divisionQuotientMap (x : H) : Q := LeftCosetSpace.mk CQ x.val

theorem measurable_divisionQuotientMap : Measurable (divisionQuotientMap F A) :=
  (LeftCosetSpace.measurable_mk CQ).comp measurable_subtype_coe

theorem divisionQuotientMap_rational_mul (q : Γ) (x : H) :
    divisionQuotientMap F A (q.val * x) = divisionQuotientMap F A x := by
  change LeftCosetSpace.mk CQ (q.val.val * x.val) = LeftCosetSpace.mk CQ x.val
  refine LeftCosetSpace.mk_subgroup_mul CQ ⟨q.val.val, ?_⟩ x.val
  apply principal_le_rationalSubgroup F G
  exact (rationalNormOneSubgroupInclusion F G q).property

variable (hG : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis F A)))

include hG in
set_option maxHeartbeats 1600000 in
/-- Integration on the Borel representatives uses the prescribed canonical quotient measure. -/
theorem measurePreserving_divisionQuotientMap (D : DivisionDomain F A) :
    MeasurePreserving (divisionQuotientMap F A) D.measure μQ := by
  have hm : MeasurePreserving (LeftCosetSpace.mk Γ) D.measure
      (normOneRationalQuotientHaarMeasure F G) := by
    rw [normOneRationalQuotientHaarMeasure_eq F G D.fundamentalDomain]
    exact LeftCosetSpace.measurePreserving_mk Γ Measure.haar D.set
  have h := (measurePreserving_canonicalNormOneQuotientHomeomorph F G hG).comp hm
  have he : (canonicalNormOneQuotientHomeomorph F G hG) ∘ (LeftCosetSpace.mk Γ) =
      divisionQuotientMap F A := by
    funext x
    rw [Function.comp_apply, coe_canonicalNormOneQuotientHomeomorph, normOneToQuotient_mk]
    rfl
  rw [he] at h
  exact h

private def quotientRepresentative (u : Lp ℂ 2 μQ) : Q → ℂ :=
  (Lp.aestronglyMeasurable u).mk u

private theorem measurable_quotientRepresentative (u : Lp ℂ 2 μQ) :
    Measurable (quotientRepresentative F A u) :=
  (Lp.aestronglyMeasurable u).measurable_mk

/-- A measurable representative of a Hilbert vector pulled back to the full norm-one group. -/
def quotientWeight (u : Lp ℂ 2 μQ) (x : H) : ℂ :=
  quotientRepresentative F A u (divisionQuotientMap F A x)

set_option maxHeartbeats 1600000 in
theorem measurable_quotientWeight (u : Lp ℂ 2 μQ) : Measurable (quotientWeight F A u) :=
  (measurable_quotientRepresentative F A u).comp (measurable_divisionQuotientMap F A)

@[simp] theorem quotientWeight_rational_mul (u : Lp ℂ 2 μQ) (q : Γ) (x : H) :
    quotientWeight F A u (q.val * x) = quotientWeight F A u x := by
  rw [quotientWeight, divisionQuotientMap_rational_mul, quotientWeight]

include hG in
set_option maxHeartbeats 1600000 in
theorem integrable_quotientWeight (D : DivisionDomain F A) (u : Lp ℂ 2 μQ) :
    Integrable (quotientWeight F A u) D.measure := by
  have h : MemLp (quotientRepresentative F A u) 2 μQ :=
    (Lp.memLp u).ae_eq (Lp.aestronglyMeasurable u).ae_eq_mk
  exact memLp_one_iff_integrable.mp
    ((h.comp_measurePreserving (measurePreserving_divisionQuotientMap F A hG D)).mono_exponent
      (by norm_num))

theorem measurable_conjQuotientWeight (u : Lp ℂ 2 μQ) :
    Measurable (fun x => star (quotientWeight F A u x)) :=
  continuous_star.measurable.comp (measurable_quotientWeight F A u)

include hG in
theorem integrable_conjQuotientWeight (D : DivisionDomain F A) (u : Lp ℂ 2 μQ) :
    Integrable (fun x => star (quotientWeight F A u x)) D.measure := by
  refine (integrable_quotientWeight F A hG D u).norm.mono'
    (measurable_conjQuotientWeight F A u).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => (norm_star _).le

set_option maxHeartbeats 1600000 in
private theorem coefficient_integral (u v : Lp ℂ 2 μQ) (g : P) :
    coefficient F A hG u v g =
      ∫ q, star (quotientRepresentative F A v q) *
        quotientRepresentative F A u (LeftCosetSpace.rightTranslate CQ g q) ∂μQ := by
  rw [coefficient, MeasureTheory.L2.inner_def]
  have hm := canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG g
  have hu := hm.quasiMeasurePreserving.ae_eq_comp (Lp.aestronglyMeasurable u).ae_eq_mk
  have hg := coeFn_rationalQuotientL2RightTranslate F G _
    (canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG) g u
  have hv := (Lp.aestronglyMeasurable v).ae_eq_mk
  apply integral_congr_ae
  filter_upwards [hu, hg, hv] with q huq hgq hvq
  simp only [Function.comp_apply] at huq
  change inner ℂ (v q) (rationalQuotientL2RightTranslate F G _
    (canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG) g u q) = _
  rw [RCLike.inner_apply', hgq, huq, hvq]
  rfl

set_option maxHeartbeats 1600000 in
private theorem coefficient_inverse_integral (u v : Lp ℂ 2 μQ) (g : P) :
    coefficient F A hG u v g⁻¹ =
      ∫ q, quotientRepresentative F A u q *
        star (quotientRepresentative F A v (LeftCosetSpace.rightTranslate CQ g q)) ∂μQ := by
  rw [coefficient_integral F A hG]
  have hm := canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG g
  have hm' := canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG g⁻¹
  let f (q : Q) := star (quotientRepresentative F A v q) *
    quotientRepresentative F A u (LeftCosetSpace.rightTranslate CQ g⁻¹ q)
  have hf : Measurable f :=
    (continuous_star.measurable.comp (measurable_quotientRepresentative F A v)).mul
      ((measurable_quotientRepresentative F A u).comp hm'.measurable)
  calc
    (∫ q, f q ∂μQ) = ∫ q, f q ∂Measure.map (LeftCosetSpace.rightTranslate CQ g) μQ := by rw [hm.map_eq]
    _ = _ := by
      rw [integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun q => by
        simp only [f, LeftCosetSpace.rightTranslate_mul, mul_inv_cancel,
          LeftCosetSpace.rightTranslate_one]
        exact mul_comm _ _

variable [Nontrivial A] (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)

include hG hdiv in
set_option maxHeartbeats 1600000 in
/-- The compact rational cover of a division unit group supplies a Borel domain with compact
closure. -/
theorem nonempty_divisionDomain : Nonempty (DivisionDomain F A) := by
  let : IsAffineHom (G).X.hom := isAffineHom_of_isAffine _
  have hs := isSplitComponent_canonicalComponent F G
  have hmax := FiniteAlgebraUnits.isMaximalSplitTorus_of_isSplitComponent (b) hdiv hs
  obtain ⟨K, hK, hcover⟩ := AdelicSiegelFactors.centralSplitCompactQuotient F G hG _ _ hmax hs.1.2
  have hc (x : H) : ∃ q : Γ, q.val * x ∈ K := by
    obtain ⟨q, hq⟩ := hcover x
    exact ⟨rationalLatticeEquiv F A q, hq⟩
  obtain ⟨D, hm, hD, _, hfd, _⟩ := LeftCosetSpace.relativelyCompactFundamentalDomain Γ
    (isDiscrete_rationalNormOneSubgroup F G) K hK hc
  exact ⟨⟨D, hm, hD, hfd _⟩⟩

include hdiv hG in
set_option maxHeartbeats 1600000 in
private theorem rightTranslate_ray (x : H) (h : H) (t : ℝ) :
    LeftCosetSpace.rightTranslate CQ (divisionRay F A t * h.val) (divisionQuotientMap F A x) =
      divisionQuotientMap F A (x * h) := by
  have hr : divisionRay F A t ∈ canonicalSubgroup F G := by
    rw [canonicalSubgroup_division_eq_positiveScalar F A hG hdiv]
    exact ⟨_, rfl⟩
  have hc : divisionRay F A t ∈ CQ := subgroup_le_rationalSubgroup F G _ _ hr
  simp only [divisionQuotientMap, LeftCosetSpace.rightTranslate_mk]
  rw [← mul_assoc,
    (divisionRay_commute F A t x.val).eq.symm, mul_assoc]
  exact LeftCosetSpace.mk_subgroup_mul CQ ⟨_, hc⟩ (x.val * h.val)

include hdiv in
set_option maxHeartbeats 1600000 in
/-- The Hilbert coefficient on the split ray is the integral of a translated pair of weights. -/
theorem coefficient_split_integral (D : DivisionDomain F A) (u v : Lp ℂ 2 μQ) (t : ℝ) (h : H) :
    coefficient F A hG u v (divisionRay F A t * h.val) =
      ∫ x : H, star (quotientWeight F A v x) * quotientWeight F A u (x * h) ∂D.measure := by
  rw [coefficient_integral F A hG]
  have hm := measurePreserving_divisionQuotientMap F A hG D
  have ht := canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG
    (divisionRay F A t * h.val)
  have hf : Measurable (fun q : Q => star (quotientRepresentative F A v q) *
      quotientRepresentative F A u
        (LeftCosetSpace.rightTranslate CQ (divisionRay F A t * h.val) q)) :=
    (continuous_star.measurable.comp (measurable_quotientRepresentative F A v)).mul
      ((measurable_quotientRepresentative F A u).comp ht.measurable)
  rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable]
  simp_rw [rightTranslate_ray F A hG hdiv, quotientWeight]

include hdiv in
set_option maxHeartbeats 1600000 in
/-- For the inverse coefficient, right invariance exchanges the roles of the two weights. -/
theorem coefficient_inverse_split_integral (D : DivisionDomain F A) (u v : Lp ℂ 2 μQ)
    (t : ℝ) (h : H) :
    coefficient F A hG u v (divisionRay F A t * h.val)⁻¹ =
      ∫ x : H, quotientWeight F A u x * star (quotientWeight F A v (x * h)) ∂D.measure := by
  rw [coefficient_inverse_integral F A hG]
  have hm := measurePreserving_divisionQuotientMap F A hG D
  have ht := canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG
    (divisionRay F A t * h.val)
  have hf : Measurable (fun q : Q => quotientRepresentative F A u q *
      star (quotientRepresentative F A v
        (LeftCosetSpace.rightTranslate CQ (divisionRay F A t * h.val) q))) :=
    (measurable_quotientRepresentative F A u).mul
      (continuous_star.measurable.comp
        ((measurable_quotientRepresentative F A v).comp ht.measurable))
  rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable]
  simp_rw [rightTranslate_ray F A hG hdiv, quotientWeight]

end Langlands.Automorphic.DivisionZeta
