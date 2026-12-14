import Langlands.BaseChange.Unitary.SimilitudeTraceWeightsReduction
import Langlands.BaseChange.Unitary.SimilitudeElementaryFunctions
import Langlands.BaseChange.Unitary.SimilitudeConstantTermDescent
import Langlands.BaseChange.Unitary.PrincipalSeriesTraceInterpolation

/-! # Regular elementary functions as principal-series elementary tests -/

noncomputable section

set_option autoImplicit false

open MeasureTheory
open Langlands.Shimura (CompactOpenLevel)

namespace Langlands.BaseChange.Unitary

namespace PrincipalSeries

variable {G : Type*} [Group G] [TopologicalSpace G] (B : BorelData G)
  [T2Space G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- For a commutative torus, the twisted elementary test of a Borel datum is the
elementary test of the general trace formula, with the level of volume one. -/
theorem elementaryTest_eq_baseChange_twisted
    (hcomm : ∀ a ∈ B.borel.M, ∀ b ∈ B.borel.M, a * b = b * a) {σ : MulAut G}
    (hσ : Continuous σ) {t : B.borel.M} (h : IsElementarySupport B σ t)
    (hopen : IsOpen (BaseChange.elementarySupport B.level B.borel.M t σ)) :
    elementaryTest B h = BaseChange.elementaryTest B.level B.borel.M t σ B.levelHaar
      B.borel.closed_M hσ hopen := by
  ext x
  rw [elementaryTest_apply]
  change _ = ((B.levelHaar (B.level.subgroup : Set G)).toReal : ℂ)⁻¹ *
    (BaseChange.elementarySupport B.level B.borel.M t σ).indicator (fun _ => (1 : ℂ)) x
  rw [levelHaar_level, ENNReal.toReal_one, Complex.ofReal_one, inv_one, one_mul,
    elementarySupport_eq_baseChange B hcomm]

omit [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- A twisted elementary support of a commutative torus is an elementary support of
the Borel datum as soon as it is open. -/
theorem isElementarySupport_of_isOpen
    (hcomm : ∀ a ∈ B.borel.M, ∀ b ∈ B.borel.M, a * b = b * a) {σ : MulAut G}
    (hσ : Continuous σ) {t : B.borel.M}
    (hopen : IsOpen (BaseChange.elementarySupport B.level B.borel.M t σ)) :
    IsElementarySupport B σ t := by
  rw [IsElementarySupport, elementarySupport_eq_baseChange B hcomm]
  exact ⟨hopen, BaseChange.isCompact_elementarySupport _ _ _ _ B.borel.closed_M hσ⟩

end PrincipalSeries

/-- The general elementary test depends on the Levi subgroup only through the subgroup. -/
theorem elementaryTest_congr_levi {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G]
    (K : CompactOpenLevel G) {M M' : Subgroup G} (hMM : M = M') (t : G) (σ : MulAut G)
    (μ : Measure G) (hM : IsClosed (M : Set G)) (hM' : IsClosed (M' : Set G))
    (hσ : Continuous σ) (hopen : IsOpen (BaseChange.elementarySupport K M t σ))
    (hopen' : IsOpen (BaseChange.elementarySupport K M' t σ)) :
    BaseChange.elementaryTest K M t σ μ hM hσ hopen =
      BaseChange.elementaryTest K M' t σ μ hM' hσ hopen' := by
  subst hMM
  rfl

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- A standard Levi whose blocks are all singletons is the diagonal torus. -/
theorem standardLevi_eq_T_of_injective (P : StandardLeviShape C.unitary)
    (hP : ∀ w, Function.Injective (P.blocks w).coordinateBlock) :
    C.standardLevi P = C.T := by
  ext g
  rw [C.mem_standardLevi_iff_offBlock_eq_zero, C.mem_T_iff]
  constructor
  · intro h i j hij
    funext w
    exact h w i j fun he => hij (hP w he)
  · intro h w i j hij
    have hne : i ≠ j := fun he => hij (congrArg _ he)
    exact congrFun (h hne) w

end SimilitudeModel

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)

/-- The volume-one Haar measure of the similitude group is the level Haar measure of
its principal-series Borel datum. -/
theorem normalizedHaar_eq_levelHaar :
    C.normalizedHaar = C.principalSeriesBorel.levelHaar :=
  rfl

end SimilitudeModel

namespace SimilitudeElementaryParameter

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] {D : UnramifiedSimilitudeDatum F n}
  (p : SimilitudeElementaryParameter D)

/-- A regular parameter has singleton base blocks. -/
theorem base_coordinateBlock_injective (hp : p.IsRegular) (w : D.base.unitary.W) :
    Function.Injective (p.base.shape.blocks w).coordinateBlock := fun i j h =>
  (hp w).injective ((p.base.weight_eq_iff w i j).mpr h)

/-- At a regular parameter the ordinary Levi is the diagonal torus. -/
theorem leviF_eq_T (hp : p.IsRegular) : p.leviF = D.base.T :=
  D.base.standardLevi_eq_T_of_injective _ (p.base_coordinateBlock_injective hp)

/-- At a regular parameter the scalar-extended Levi is the diagonal torus. -/
theorem leviL_eq_T (hp : p.IsRegular) : p.leviL = D.upper.T :=
  D.upper.standardLevi_eq_T_of_injective _ fun w => by
    rw [p.blocks_eq w]
    exact p.base_coordinateBlock_injective hp _

/-- At a regular parameter with the hyperspecial level, the ordinary elementary function
is the elementary test of the principal-series Borel datum. -/
theorem elementaryFunction_eq_elementaryTest (hp : p.IsRegular)
    (hoF : IsOpen (BaseChange.elementarySupport D.base.K p.leviF p.base.t.val 1)) :
    ∃ h : PrincipalSeries.IsElementarySupport D.base.principalSeriesBorel 1 p.base.t,
      elementaryFunction p D.base.K hoF =
        PrincipalSeries.elementaryTest D.base.principalSeriesBorel h := by
  let B := D.base.principalSeriesBorel
  have hT : p.leviF = D.base.T := p.leviF_eq_T hp
  have hcomm : ∀ a ∈ B.borel.M, ∀ b ∈ B.borel.M, a * b = b * a := fun a ha b hb =>
    (D.base.torus_commute ⟨a, ha⟩ ⟨b, hb⟩).eq
  have h1 : Continuous ((1 : MulAut D.base.G) : D.base.G → D.base.G) := by
    change Continuous (id : D.base.G → D.base.G)
    exact continuous_id
  have hopen : IsOpen (BaseChange.elementarySupport B.level B.borel.M p.base.t.val 1) := by
    exact (congrArg (fun M => IsOpen (BaseChange.elementarySupport D.base.K M
      (p.base.t : D.base.G) 1)) hT).mp hoF
  refine ⟨PrincipalSeries.isElementarySupport_of_isOpen B hcomm h1 hopen, ?_⟩
  rw [PrincipalSeries.elementaryTest_eq_baseChange_twisted B hcomm h1 _ hopen]
  exact elementaryTest_congr_levi _ hT _ _ _ _ _ _ _ _

/-- At a regular parameter with the hyperspecial level, the twisted elementary function
is the twisted elementary test of the principal-series Borel datum. -/
theorem twistedElementaryFunction_eq_elementaryTest (hp : p.IsRegular)
    (hσ : Continuous D.action)
    (hoL : IsOpen (BaseChange.elementarySupport D.upper.K p.leviL p.upper.t.val D.action)) :
    ∃ h : PrincipalSeries.IsElementarySupport D.upper.principalSeriesBorel D.action p.upper.t,
      twistedElementaryFunction p D.upper.K hσ hoL =
        PrincipalSeries.elementaryTest D.upper.principalSeriesBorel h := by
  let B := D.upper.principalSeriesBorel
  have hT : p.leviL = D.upper.T := p.leviL_eq_T hp
  have hcomm : ∀ a ∈ B.borel.M, ∀ b ∈ B.borel.M, a * b = b * a := fun a ha b hb =>
    (D.upper.torus_commute ⟨a, ha⟩ ⟨b, hb⟩).eq
  have hopen : IsOpen (BaseChange.elementarySupport B.level B.borel.M p.upper.t.val D.action) := by
    exact (congrArg (fun M => IsOpen (BaseChange.elementarySupport D.upper.K M
      (p.upper.t : D.upper.G) D.action)) hT).mp hoL
  refine ⟨PrincipalSeries.isElementarySupport_of_isOpen B hcomm hσ hopen, ?_⟩
  rw [PrincipalSeries.elementaryTest_eq_baseChange_twisted B hcomm hσ _ hopen]
  exact elementaryTest_congr_levi _ hT _ _ _ _ _ _ _ _

end SimilitudeElementaryParameter

end Langlands.BaseChange.Unitary

namespace Langlands.BaseChange.Unitary.PrincipalSeries

open CyclicBorelAction.NormComparison

variable {G : Type*} [Group G] [TopologicalSpace G] (B : BorelData G)

/-- Two torus points represent the same right coset of the compact torus level. -/
def SameTorusCoset (t u : B.borel.M) : Prop := t⁻¹ * u ∈ B.torusLevel.subgroup

private theorem support_subset_of_sameTorusCoset (σ : MulAut G) {t u : B.borel.M}
    (h : SameTorusCoset B t u) : elementarySupport B σ u ⊆ elementarySupport B σ t := by
  rintro _ ⟨k, m, rfl⟩
  refine ⟨k, (⟨t⁻¹ * u, h⟩ : B.torusLevel.subgroup) * m, ?_⟩
  change _ * (t : G) * (((t : G)⁻¹ * (u : G)) * ((m : B.borel.M) : G)) * _ = _
  group

theorem testValues_eq_of_sameTorusCoset [T2Space G] (σ : MulAut G) {t u : B.borel.M}
    (h : SameTorusCoset B t u) (d : HarmonicAnalysis.SchwartzBruhat G → ℂ) :
    testValues B σ d t = testValues B σ d u := by
  have h' : SameTorusCoset B u t := by
    simpa only [SameTorusCoset, mul_inv_rev, inv_inv] using B.torusLevel.subgroup.inv_mem h
  have he := Set.Subset.antisymm (support_subset_of_sameTorusCoset B σ h')
    (support_subset_of_sameTorusCoset B σ h)
  have hi : IsElementarySupport B σ t ↔ IsElementarySupport B σ u := by
    rw [IsElementarySupport, IsElementarySupport, he]
  by_cases ht : IsElementarySupport B σ t
  · rw [testValues, testValues, dite_eq_left ht, dite_eq_left (hi.mp ht)]
    congr 1
    ext x
    rw [elementaryTest_apply, elementaryTest_apply, he]
  rw [testValues, testValues, dite_eq_right ht, dite_eq_right (mt hi.mpr ht)]

end Langlands.BaseChange.Unitary.PrincipalSeries
