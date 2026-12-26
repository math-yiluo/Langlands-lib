import Langlands.Endoscopy.SimultaneousTransfer.LocalImage
import Langlands.Endoscopy.SimultaneousTransfer.ProjectionInjective

/-! # The simultaneous conditions on functions with auxiliary character -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme HarmonicAnalysis
open scoped PointInstances

universe u w
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace Tests
variable (A : Tests.{u,u})

/-- A linear choice of test in each orbital class. -/
def chooseTest : A.Q →ₗ[ℂ] A.Test :=
  (A.kernel.mkQ.exists_rightInverse_of_surjective A.kernel.range_mkQ).choose

theorem classOf_chooseTest (x : A.Q) : A.classOf (A.chooseTest x) = x :=
  LinearMap.congr_fun (A.kernel.mkQ.exists_rightInverse_of_surjective A.kernel.range_mkQ).choose_spec x
end Tests

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (laws : DescentLaws.{u})

namespace TargetLevi
variable {Y V : StableSpace F} (W : TargetLevi Y V)

/-- The actual auxiliary constant term must have the prescribed stable orbital values. -/
def restrictsTo (f : Y.E.testSpace Y.S.χ) (g : V.E.testSpace V.S.χ) : Prop :=
  ∃ k : V.E.testSpace V.S.χ, (∀ x, k.val x = W.W.constant Y.S f x) ∧
    ∀ q, V.tests.orbital q k = V.tests.orbital q g

theorem restrictsTo_iff (f : Y.E.testSpace Y.S.χ) (g : V.E.testSpace V.S.χ) :
    W.restrictsTo f g ↔ W.restrict laws (Y.tests.classOf f) = V.tests.classOf g := by
  obtain ⟨k, hk, eq⟩ := W.onTests laws f
  rw [eq, V.tests.classOf_eq_iff]
  constructor
  · rintro ⟨k', hk', h⟩
    have he : k = k' := Subtype.ext (funext fun x => (hk x).trans (hk' x).symm)
    exact he.symm ▸ h
  · exact fun h => ⟨k, hk, h⟩
end TargetLevi

namespace LocalFamily
variable (Z : LocalFamily.{u,w} F)

abbrev AuxiliaryTests := ∀ i : Z.Plus, (Z.Y i).E.testSpace (Z.Y i).S.χ

/-- Stable conditions on auxiliary functions, keeping each embedding separately. -/
def compatibleTests (g : Z.AuxiliaryTests) : Prop :=
  (∀ i, ∀ c ∈ (Z.sym i).members, ∀ q,
    (Z.Y i).tests.orbital q (c.C.tests (g i)) = (Z.Y i).tests.orbital q (g i)) ∧
  (∀ e r, (Z.targetLevi e r).restrictsTo (g (Z.top e)) (g (Z.pair e r))) ∧
  ∀ e r, (Z.other e r).restrictsTo (g (Z.top e)) 0

def tupleClass : Z.AuxiliaryTests →ₗ[ℂ] (Z.diagram laws).Extended :=
  LinearMap.pi fun i => (Z.Y i).tests.classOf.comp (LinearMap.proj i)

theorem compatibleTests_iff (g : Z.AuxiliaryTests) :
    Z.compatibleTests g ↔ Z.tupleClass laws g ∈ (Z.diagram laws).simultaneous := by
  constructor
  · rintro ⟨aut, rel, irr⟩
    refine ⟨?_, fun e r => ((Z.targetLevi e r).restrictsTo_iff laws _ _).mp (rel e r), ?_⟩
    · rintro i _ ⟨c, hc, rfl⟩
      exact (c.onTests laws (g i)).trans (((Z.Y i).tests.classOf_eq_iff _ _).mpr (aut i c hc))
    · intro e r
      exact (((Z.other e r).restrictsTo_iff laws _ _).mp (irr e r)).trans (map_zero _)
  · rintro ⟨aut, rel, irr⟩
    refine ⟨?_, fun e r => ((Z.targetLevi e r).restrictsTo_iff laws _ _).mpr (rel e r), ?_⟩
    · intro i c hc
      exact ((Z.Y i).tests.classOf_eq_iff _ _).mp
        ((c.onTests laws (g i)).symm.trans (aut i _ ⟨c, hc, rfl⟩))
    · intro e r
      exact ((Z.other e r).restrictsTo_iff laws _ _).mpr ((irr e r).trans (map_zero _).symm)

/-- All functions passing the three simultaneous tests, before quotienting. -/
def testFamilies : Submodule ℂ Z.AuxiliaryTests :=
  (Z.diagram laws).simultaneous.comap (Z.tupleClass laws)

def toFamily : Z.testFamilies laws →ₗ[ℂ] (Z.diagram laws).simultaneous :=
  ((Z.tupleClass laws).comp (Z.testFamilies laws).subtype).codRestrict _ fun g => g.property

def chooseFamily : (Z.diagram laws).simultaneous →ₗ[ℂ] Z.testFamilies laws := by
  let s : (Z.diagram laws).simultaneous →ₗ[ℂ] Z.AuxiliaryTests :=
    LinearMap.pi fun i => (Z.Y i).tests.chooseTest.comp
      ((LinearMap.proj i).comp (Z.diagram laws).simultaneous.subtype)
  refine s.codRestrict _ fun t => ?_
  have he : Z.tupleClass laws (s t) = t.val := funext fun i =>
    (Z.Y i).tests.classOf_chooseTest (t.val i)
  change Z.tupleClass laws (s t) ∈ (Z.diagram laws).simultaneous
  exact he.symm ▸ t.property

theorem toFamily_chooseFamily (t : (Z.diagram laws).simultaneous) :
    Z.toFamily laws (Z.chooseFamily laws t) = t :=
  Subtype.ext (funext fun i => (Z.Y i).tests.classOf_chooseTest (t.val i))

theorem toFamily_eq_iff (g k : Z.testFamilies laws) :
    Z.toFamily laws g = Z.toFamily laws k ↔
      ∀ i q, (Z.Y i).tests.orbital q (g.val i) = (Z.Y i).tests.orbital q (k.val i) := by
  rw [Subtype.ext_iff, funext_iff]
  exact forall_congr' fun i => (Z.Y i).tests.classOf_eq_iff _ _

/-- Strong rows at the top detect the whole family of stable classes. -/
theorem toFamily_eq_iff_top (g k : Z.testFamilies laws) :
    Z.toFamily laws g = Z.toFamily laws k ↔
      ∀ e (q : (Z.main e).rows.regular),
        (Z.Y (Z.top e)).tests.orbital q.val (g.val (Z.top e)) =
          (Z.Y (Z.top e)).tests.orbital q.val (k.val (Z.top e)) := by
  refine ⟨fun h e q => (Z.toFamily_eq_iff laws g k).mp h _ q.val, fun h => ?_⟩
  apply projectionInjective _ (Z.covers laws)
  funext e
  exact (Z.determination laws e).eq_of_eval_eq (h e)

/-- Quotient of the compatible functions by the joint stable kernel. -/
def familyQuotient :=
  (Z.toFamily laws).quotKerEquivOfSurjective
    (fun t => ⟨Z.chooseFamily laws t, Z.toFamily_chooseFamily laws t⟩)

theorem familyQuotient_mk (g : Z.testFamilies laws) :
    Z.familyQuotient laws (Submodule.Quotient.mk g) = Z.toFamily laws g := rfl

end LocalFamily
end Langlands.Endoscopy.SimultaneousTransfer
