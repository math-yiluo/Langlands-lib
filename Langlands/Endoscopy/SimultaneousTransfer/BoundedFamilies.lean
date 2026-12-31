import Langlands.Endoscopy.SimultaneousTransfer.RegularFamilies
import Langlands.Endoscopy.SimultaneousTransfer.RegularRestriction

/-! # Simultaneous matching and shared parabolic tests under regular bounds -/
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
  [IsNonarchimedeanLocalField F] [CharZero F] (Z : LocalFamily.{u,w} F)

/-- The compact regular bound may be chosen separately at each elliptic occurrence. -/
def boundedClasses : Submodule ℂ Z.X.tests.Q := ⨅ e, (Z.main e).boundedClasses

omit [CharZero F] in
theorem mem_boundedClasses (f : SchwartzBruhat (rationalPoints Z.X.G))
    (hf : ∀ p, f p ≠ 0 → Nonempty (RegularModel Z.X.α p)) :
    Z.X.tests.classOf f ∈ Z.boundedClasses :=
  (Submodule.mem_iInf _).mpr fun e => (Z.main e).mem_boundedClasses f hf

variable (R : RowLaws.{u}) (C : Z.Compatible)

include C in
theorem simultaneous_lower_bounded {x : Z.X.tests.Q} (hx : x ∈ Z.boundedClasses)
    {t : (Z.diagram R.toDescentLaws).simultaneous}
    (h : ∀ e, (Z.main e).rows.Solves x (t.val (Z.top e)))
    (p : Z.Proper) (i : Z.Plus) (hi : Z.label i = some p) :
    (Z.lower p i hi).rows.Solves ((Z.sourceLevi p).constant R.toDescentLaws x) (t.val i) := by
  rcases Z.covered i with ⟨e, rfl⟩ | ⟨e, r, rfl⟩
  · rw [(Z.top_iff _).mpr ⟨e, rfl⟩] at hi
    contradiction
  · have he : (Z.targetLevi e r).restrict R.toDescentLaws (t.val (Z.top e)) =
        t.val (Z.pair e r) := t.property.2.1 e r
    rw [← he]
    exact (Z.main e).solves_restrict_bounded R (Z.lower p _ hi) (Z.sourceLevi p)
      (Z.targetLevi e r) (C.relevant e r p hi) ((Submodule.mem_iInf _).mp hx e) (h e)

include R C in
/-- All occurrences over a fixed source Levi use the same normalized integral. -/
theorem matchesProper_of_bounded (f : SchwartzBruhat (rationalPoints Z.X.G))
    (hf : Z.X.tests.classOf f ∈ Z.boundedClasses) (g : Z.AuxiliaryTests)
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
  exact Z.simultaneous_lower_bounded R C hf (t := t) hs p i hi

variable (var : ∀ e, (Z.main e).SliceVariation)

include var in
theorem boundedClasses_le_transferDomain : Z.boundedClasses ≤ Z.transferDomain := by
  intro x hx e
  obtain ⟨f, rfl⟩ := Z.X.tests.kernel.mkQ_surjective x
  obtain ⟨g, _, hg⟩ := (Z.main e).transfer_compact f (var e)
    ((Z.main e).compactRows_of_bounded ((Submodule.mem_iInf _).mp hx e))
  exact ⟨_, ((Z.main e).rows.solves_iff f g).mpr hg⟩

/-- A single linear choice of auxiliary test functions for bounded classes. -/
def boundedTests : Z.boundedClasses →ₗ[ℂ] Z.AuxiliaryTests :=
  (Z.domainTests R C).comp (Submodule.inclusion (Z.boundedClasses_le_transferDomain var))

theorem boundedTests_spec (f : SchwartzBruhat (rationalPoints Z.X.G))
    (hf : Z.X.tests.classOf f ∈ Z.boundedClasses) :
    let g := Z.boundedTests R C var ⟨_, hf⟩
    Z.compatibleTests g ∧ Z.matchesTests f g ∧ Z.matchesProper f g ∧
      ∀ e y, (g (Z.top e)).val y ≠ 0 → (Z.Y (Z.top e)).E.project y ∈ (Z.main e).N.strongLocus := by
  have h := Z.boundedClasses_le_transferDomain var hf
  have hc := Z.compatible_domainTests R C ⟨_, h⟩
  have ht := Z.domainTests_matches R C f h
  refine ⟨hc, ht, Z.matchesProper_of_bounded R C f hf _ hc ht, ?_⟩
  intro e
  obtain ⟨g, hg, hs⟩ := (Z.main e).transfer_compact f (var e)
    ((Z.main e).compactRows_of_bounded ((Submodule.mem_iInf _).mp hf e))
  exact Z.domainTests_strong R C ⟨_, h⟩ e g hg (((Z.main e).rows.solves_iff f g).mpr hs)

include R C var in
/-- Elliptic variation alone suffices for the full family of equations on
regular-supported tests, including every proper Levi occurrence. -/
theorem regular_full_auxiliary (f : SchwartzBruhat (rationalPoints Z.X.G))
    (hf : ∀ p, f p ≠ 0 → Nonempty (RegularModel Z.X.α p)) :
    ∃ g : Z.AuxiliaryTests, Z.compatibleTests g ∧ Z.matchesTests f g ∧ Z.matchesProper f g ∧
      ∀ e y, (g (Z.top e)).val y ≠ 0 → (Z.Y (Z.top e)).E.project y ∈ (Z.main e).N.strongLocus :=
  ⟨_, Z.boundedTests_spec R C var f (Z.mem_boundedClasses f hf)⟩

end LocalFamily
end Langlands.Endoscopy.SimultaneousTransfer
