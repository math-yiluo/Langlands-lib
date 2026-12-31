import Langlands.Endoscopy.SimultaneousTransfer.RegularSimultaneous
import Langlands.Endoscopy.SimultaneousTransfer.BranchTransfer

/-! # Simultaneous matching by functions with control of elliptic support -/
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

namespace Tests
variable (A : Tests.{u,u}) (U : Submodule ℂ A.Test)

/-- Choose representatives inside a subspace whenever this is possible. -/
theorem section_submodule : ∃ s : A.Q →ₗ[ℂ] A.Test, (∀ x, A.classOf (s x) = x) ∧
    ∀ f ∈ U, s (A.classOf f) ∈ U := by
  let p := A.classOf.comp U.subtype
  obtain ⟨l, hl⟩ := p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict
  obtain ⟨k, hk⟩ := l.exists_extend
  let a := U.subtype.comp k
  refine ⟨a + A.chooseTest.comp (LinearMap.id - A.classOf.comp a), ?_, ?_⟩
  · intro x
    change A.classOf (a x + A.chooseTest (x - A.classOf (a x))) = x
    rw [map_add, classOf_chooseTest, add_comm, sub_add_cancel]
  · intro f hf
    have he : A.classOf (a (A.classOf f)) = A.classOf f := by
      let z := p.rangeRestrict ⟨f, hf⟩
      have eq : k z.val = l z := LinearMap.congr_fun hk z
      change p (k z.val) = z.val
      rw [eq]
      exact congrArg Subtype.val (LinearMap.congr_fun hl z)
    change a (A.classOf f) + A.chooseTest (A.classOf f - A.classOf (a (A.classOf f))) ∈ U
    rw [he, sub_self, map_zero, add_zero]
    exact (k _).property

def sectionIn : A.Q →ₗ[ℂ] A.Test := (A.section_submodule U).choose

theorem classOf_sectionIn (x : A.Q) : A.classOf (A.sectionIn U x) = x :=
  (A.section_submodule U).choose_spec.1 x

theorem sectionIn_mem (f : A.Test) (hf : f ∈ U) : A.sectionIn U (A.classOf f) ∈ U :=
  (A.section_submodule U).choose_spec.2 f hf

end Tests

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

/-- Auxiliary functions supported over the strong norm locus. -/
def LocalMatching.strongTests {X : SourceSpace F} {Y : StableSpace F} (A : LocalMatching X Y) :
    Submodule ℂ Y.tests.Test where
  carrier := {g | ∀ y, g.val y ≠ 0 → Y.E.project y ∈ A.N.strongLocus}
  zero_mem' := fun _ h => (h rfl).elim
  add_mem' := by
    intro g k hg hk y hy
    change g.val y + k.val y ≠ 0 at hy
    by_cases h : g.val y = 0
    · exact hk y (by simpa only [h, zero_add] using hy)
    · exact hg y h
  smul_mem' := by
    intro a g hg y hy
    apply hg y
    intro h
    change a • g.val y ≠ 0 at hy
    exact hy (by rw [h, smul_zero])

namespace LocalFamily
variable (Z : LocalFamily.{u,w} F) (R : RowLaws.{u}) (C : Z.Compatible)

/-- The support condition at an elliptic coordinate, extended by the whole
space on the proper coordinates. -/
def supportSpace (i : Z.Plus) : Submodule ℂ (Z.Y i).tests.Test :=
  ⨅ e, ⨅ h : Z.top e = i, h ▸ (Z.main e).strongTests

omit [CharZero F] in
theorem supportSpace_top (e : Z.Ell) : Z.supportSpace (Z.top e) = (Z.main e).strongTests := by
  ext g
  simp only [supportSpace, Submodule.mem_iInf]
  refine ⟨fun h => h e rfl, ?_⟩
  intro hg e' he
  obtain rfl := Z.top.injective he
  exact hg

/-- One linear choice for the entire domain of elliptic matching. -/
def domainTests : Z.transferDomain →ₗ[ℂ] Z.AuxiliaryTests :=
  LinearMap.pi fun i => ((Z.Y i).tests.sectionIn (Z.supportSpace i)).comp
    ((LinearMap.proj i).comp ((Z.diagram R.toDescentLaws).simultaneous.subtype.comp
      (Z.domainTransfer R C)))

theorem tupleClass_domainTests (x : Z.transferDomain) :
    Z.tupleClass R.toDescentLaws (Z.domainTests R C x) = (Z.domainTransfer R C x).val :=
  funext fun i => (Z.Y i).tests.classOf_sectionIn _ _

theorem compatible_domainTests (x : Z.transferDomain) : Z.compatibleTests (Z.domainTests R C x) := by
  apply (Z.compatibleTests_iff R.toDescentLaws _).mpr
  rw [Z.tupleClass_domainTests R C x]
  exact (Z.domainTransfer R C x).property

theorem domainTests_matches (f : Z.X.tests.Test) (h : Z.X.tests.classOf f ∈ Z.transferDomain) :
    Z.matchesTests f (Z.domainTests R C ⟨_, h⟩) := by
  intro e
  apply ((Z.main e).rows.solves_iff f _).mp
  have he : (Z.Y (Z.top e)).tests.classOf (Z.domainTests R C ⟨_, h⟩ (Z.top e)) =
      (Z.domainTransfer R C ⟨_, h⟩).val (Z.top e) :=
    congrFun (Z.tupleClass_domainTests R C ⟨_, h⟩) (Z.top e)
  rw [he]
  exact Z.domainTransfer_solves R C _ e

/-- Elliptic support is preserved whenever a separate matching function
with that support exists for the coordinate in question. -/
theorem domainTests_strong (x : Z.transferDomain) (e : Z.Ell) (g : (Z.Y (Z.top e)).tests.Test)
    (hg : g ∈ (Z.main e).strongTests)
    (hs : (Z.main e).rows.Solves x.val ((Z.Y (Z.top e)).tests.classOf g)) :
    Z.domainTests R C x (Z.top e) ∈ (Z.main e).strongTests := by
  have he := (Z.domainTransfer_solves R C x e).unique ((Z.main e).determines R.toDescentLaws) hs
  change (Z.Y (Z.top e)).tests.sectionIn (Z.supportSpace (Z.top e))
    ((Z.domainTransfer R C x).val (Z.top e)) ∈ (Z.main e).strongTests
  rw [Z.supportSpace_top, he]
  exact (Z.Y (Z.top e)).tests.sectionIn_mem _ g hg

include R C in
/-- One parabolic test for all occurrences over a fixed proper Levi. -/
theorem matchesProper_of_top (var : ∀ p i (hi : Z.label i = some p), (Z.lower p i hi).SliceVariation)
    (f : SchwartzBruhat (rationalPoints Z.X.G)) (g : Z.AuxiliaryTests)
    (hg : Z.compatibleTests g) (ht : Z.matchesTests f g) : Z.matchesProper f g := by
  let t : (Z.diagram R.toDescentLaws).simultaneous :=
    ⟨Z.tupleClass R.toDescentLaws g, (Z.compatibleTests_iff R.toDescentLaws _).mp hg⟩
  have hs (e) : (Z.main e).rows.Solves (Z.X.tests.classOf f) (t.val (Z.top e)) :=
    ((Z.main e).rows.solves_iff f (g (Z.top e))).mpr (ht e)
  intro p
  obtain ⟨k, hk, cls⟩ := (Z.sourceLevi p).onTests R.toDescentLaws f
  refine ⟨k, hk, fun i hi => ?_⟩
  apply ((Z.lower p i hi).rows.solves_iff k (g i)).mp
  rw [← cls]
  exact Z.simultaneous_lower R C (t := t) hs p i hi (var p i hi)

include R C in
/-- Realize all the elliptic equations simultaneously with support above
the respective strong loci. -/
theorem regular_auxiliary (var : ∀ e, (Z.main e).SliceVariation)
    (f : SchwartzBruhat (rationalPoints Z.X.G))
    (hf : ∀ p, f p ≠ 0 → Nonempty (RegularModel Z.X.α p)) :
    ∃ g : Z.AuxiliaryTests, Z.compatibleTests g ∧ Z.matchesTests f g ∧
      ∀ e y, (g (Z.top e)).val y ≠ 0 → (Z.Y (Z.top e)).E.project y ∈ (Z.main e).N.strongLocus := by
  have h := Z.regular_mem_transferDomain var f hf
  refine ⟨_, Z.compatible_domainTests R C ⟨_, h⟩, Z.domainTests_matches R C f h, ?_⟩
  intro e
  obtain ⟨g, hg, hs⟩ := (Z.main e).transfer_regular f (var e) hf
  exact Z.domainTests_strong R C _ e g hg (((Z.main e).rows.solves_iff f g).mpr hs)

end LocalFamily
end Langlands.Endoscopy.SimultaneousTransfer
