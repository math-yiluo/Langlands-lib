import Langlands.Endoscopy.SimultaneousTransfer.RegularFamilies

/-! # Recognizing compatible auxiliary families from generic proper rows -/
noncomputable section
universe u w
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

namespace LocalFamily
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  (Z : LocalFamily.{u,w} F) (R : RowLaws.{u}) (C : Z.Compatible)

local notation "d" => R.toDescentLaws

/-- Dense open matching for the common constant term in each proper pair coordinate. -/
def genericProper (f : Z.X.tests.Test) (g : Z.AuxiliaryTests) : Prop :=
  ∀ p i (hi : Z.label i = some p), (Z.lower p i hi).GenericSolution
    ((Z.sourceLevi p).constant d (Z.X.tests.classOf f)) ((Z.Y i).tests.classOf (g i))

variable {f : SchwartzBruhat (rationalPoints Z.X.G)} {g : Z.AuxiliaryTests}

theorem genericProper_of_matches (hp : Z.matchesProper f g) : Z.genericProper R f g := by
  intro p i hi
  obtain ⟨k, hk, eq⟩ := hp p
  obtain ⟨k', hk', cls⟩ := (Z.sourceLevi p).onTests d f
  have ke : k' = k := Subtype.ext (funext fun x => (hk' x).trans (hk x).symm)
  rw [cls, ke]
  exact (Z.lower p i hi).generic_of_solves (((Z.lower p i hi).rows.solves_iff k _).mpr (eq i hi))

omit [CharZero F] in
theorem mem_domain_of_matches (ht : Z.matchesTests f g) : Z.X.tests.classOf f ∈ Z.transferDomain :=
  fun e => ⟨_, ((Z.main e).rows.solves_iff f (g (Z.top e))).mpr (ht e)⟩

/-- The generic proper rows determine *every* auxiliary class, even for a family
whose compatibility has yet to be established. -/
theorem tuple_eq_of_generic (ht : Z.matchesTests f g) (hp : Z.genericProper R f g) :
    Z.tupleClass d g = (Z.domainTransfer R C ⟨_, Z.mem_domain_of_matches ht⟩).val := by
  let x : Z.transferDomain := ⟨_, Z.mem_domain_of_matches ht⟩
  funext i
  cases hi : Z.label i with
  | none =>
    obtain ⟨e, rfl⟩ := (Z.top_iff i).mp hi
    exact (((Z.main e).rows.solves_iff f (g (Z.top e))).mpr (ht e)).unique
      ((Z.main e).determines d) (Z.domainTransfer_solves R C x e)
  | some p =>
    exact (hp p i hi).unique R.locallyConstant (Z.simultaneous_generic R C
      (t := Z.domainTransfer R C x) (Z.domainTransfer_solves R C x) p i hi)

include C in
theorem compatible_iff_genericProper (ht : Z.matchesTests f g) :
    Z.compatibleTests g ↔ Z.genericProper R f g := by
  constructor
  · intro hg
    let t : (Z.diagram d).simultaneous := ⟨Z.tupleClass d g, (Z.compatibleTests_iff d _).mp hg⟩
    exact Z.simultaneous_generic R C (t := t) (x := Z.X.tests.classOf f)
      (fun e => ((Z.main e).rows.solves_iff f (g (Z.top e))).mpr (ht e))
  · intro hp
    rw [Z.compatibleTests_iff d, Z.tuple_eq_of_generic R C ht hp]
    exact (Z.domainTransfer R C _).property

include R C in
theorem compatible_of_matches (ht : Z.matchesTests f g) (hp : Z.matchesProper f g) :
    Z.compatibleTests g :=
  (Z.compatible_iff_genericProper R C ht).mpr (Z.genericProper_of_matches R hp)

variable (var : ∀ p i (hi : Z.label i = some p), (Z.lower p i hi).SliceVariation)

include var in
/-- The inverse image of the actual domain range in auxiliary tests. -/
theorem mem_range_iff_matches (g : Z.AuxiliaryTests) :
    (∃ x : Z.transferDomain, Z.tupleClass d g = (Z.domainTransfer R C x).val) ↔
    ∃ f : SchwartzBruhat (rationalPoints Z.X.G), Z.matchesTests f g ∧ Z.matchesProper f g := by
  constructor
  · rintro ⟨x, hx⟩
    have hg := (Z.compatibleTests_iff d g).mpr (hx.symm ▸ (Z.domainTransfer R C x).property)
    let f := Z.X.tests.chooseTest x.val
    have ht : Z.matchesTests f g := by
      intro e
      apply ((Z.main e).rows.solves_iff f _).mp
      change (Z.main e).rows.Solves (Z.X.tests.classOf (Z.X.tests.chooseTest x.val))
        (Z.tupleClass d g (Z.top e))
      rw [Tests.classOf_chooseTest, hx]
      exact Z.domainTransfer_solves R C x e
    exact ⟨f, ht, Z.matchesProper_of_top R C var f g hg ht⟩
  · rintro ⟨f, ht, hp⟩
    exact ⟨_, Z.tuple_eq_of_generic R C ht (Z.genericProper_of_matches R hp)⟩

include var in
theorem surjective_iff_test_range : Function.Surjective (Z.domainTransfer R C) ↔
    ∀ g : Z.AuxiliaryTests, Z.compatibleTests g ↔
      ∃ f : SchwartzBruhat (rationalPoints Z.X.G), Z.matchesTests f g ∧ Z.matchesProper f g := by
  constructor
  · intro h g
    rw [← Z.mem_range_iff_matches R C var g, Z.compatibleTests_iff d]
    constructor
    · intro hg
      obtain ⟨x, hx⟩ := h ⟨_, hg⟩
      exact ⟨x, congrArg Subtype.val hx.symm⟩
    · rintro ⟨x, hx⟩
      rw [hx]
      exact (Z.domainTransfer R C x).property
  · intro h t
    let g := Z.chooseFamily d t
    obtain ⟨x, hx⟩ := (Z.mem_range_iff_matches R C var g.val).mpr
      ((h g.val).mp ((Z.compatibleTests_iff d _).mpr g.property))
    exact ⟨x, (show Z.domainTransfer R C x = Z.toFamily d g from Subtype.ext hx.symm).trans
      (Z.toFamily_chooseFamily d t)⟩

end LocalFamily
end Langlands.Endoscopy.SimultaneousTransfer
