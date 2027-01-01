import Langlands.Endoscopy.SimultaneousTransfer.FiberCluster
import Langlands.Endoscopy.SimultaneousTransfer.RegularFamilies

/-! # A local indicator criterion for simultaneous matching of test functions -/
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

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

namespace LocalFamily
variable (Z : LocalFamily.{u,w} F) (R : RowLaws.{u}) (C : Z.Compatible)

/-- Tests on the closed singular source sets of the elliptic coordinates and
cluster values on the singular fibers of all relevant pair occurrences. -/
structure IndicatorConditions : Prop where
  elliptic : ∀ e, LocalIndicators (Z.main e).singularSources (· ∈ (Z.main e).solvableTests)
  pair : ∀ e r p (hi : Z.label (Z.pair e r) = some p),
    (Z.main e).FiberCluster R (Z.lower p _ hi) (Z.sourceLevi p) (Z.targetLevi e r)

variable (var : ∀ e, (Z.main e).SliceVariation) (H : Z.IndicatorConditions R)

include var H in
theorem top_of_indicators : Z.TopExists := fun e =>
  ((Z.main e).existsMatches_iff_indicators (var e)).mpr (H.elliptic e)

include C in
theorem solves_pair_iff_cluster (T : Z.TopExists) (e : Z.Ell) (r : Z.Relevant e) (p : Z.Proper)
    (hi : Z.label (Z.pair e r) = some p) :
    (∀ x : Z.X.tests.Q, (Z.lower p _ hi).rows.Solves ((Z.sourceLevi p).constant R.toDescentLaws x)
      ((Z.targetLevi e r).restrict R.toDescentLaws
        ((Z.main e).transfer R.toDescentLaws (T e) x))) ↔
      (Z.main e).FiberCluster R (Z.lower p _ hi) (Z.sourceLevi p) (Z.targetLevi e r) :=
  (Z.main e).solves_iff_fiberCluster R _ _ _ (C.relevant e r p hi) (T e)

/-- All elliptic coordinates of a compatible family of matches are forced. -/
theorem match_eq_transfer (T : Z.TopExists) (f : Z.X.tests.Test) (g : Z.AuxiliaryTests)
    (ht : Z.matchesTests f g) (e : Z.Ell) :
    (Z.Y (Z.top e)).tests.classOf (g (Z.top e)) =
      (Z.main e).transfer R.toDescentLaws (T e) (Z.X.tests.classOf f) :=
  (((Z.main e).rows.solves_iff f _).mpr (ht e)).unique ((Z.main e).determines R.toDescentLaws)
    (fun j => ((Z.main e).isTransfer R.toDescentLaws (T e)).eval_apply j _)

theorem proper_iff_pair (T : Z.TopExists) (f : SchwartzBruhat (rationalPoints Z.X.G))
    (g : Z.AuxiliaryTests) (hg : Z.compatibleTests g) (ht : Z.matchesTests f g) :
    Z.matchesProper f g ↔ ∀ e r p (hi : Z.label (Z.pair e r) = some p),
      (Z.lower p _ hi).rows.Solves ((Z.sourceLevi p).constant R.toDescentLaws (Z.X.tests.classOf f))
        ((Z.targetLevi e r).restrict R.toDescentLaws
          ((Z.main e).transfer R.toDescentLaws (T e) (Z.X.tests.classOf f))) := by
  have he (e) (r : Z.Relevant e) : (Z.targetLevi e r).restrict R.toDescentLaws
      ((Z.main e).transfer R.toDescentLaws (T e) (Z.X.tests.classOf f)) =
      (Z.Y (Z.pair e r)).tests.classOf (g (Z.pair e r)) := by
    rw [← Z.match_eq_transfer R T f g ht e]
    exact ((Z.compatibleTests_iff R.toDescentLaws g).mp hg).2.1 e r
  constructor
  · intro h e r p hi
    obtain ⟨k, hk, eq⟩ := h p
    obtain ⟨k', hk', cls⟩ := (Z.sourceLevi p).onTests R.toDescentLaws f
    have ke : k' = k := Subtype.ext (funext fun x => (hk' x).trans (hk x).symm)
    rw [he, cls, ke]
    exact ((Z.lower p _ hi).rows.solves_iff k _).mpr (eq _ hi)
  · intro h p
    obtain ⟨k, hk, cls⟩ := (Z.sourceLevi p).onTests R.toDescentLaws f
    refine ⟨k, hk, fun i hi => ?_⟩
    rcases Z.covered i with ⟨e, rfl⟩ | ⟨e, r, rfl⟩
    · rw [(Z.top_iff _).mpr ⟨e, rfl⟩] at hi
      contradiction
    · have hs := h e r p hi
      rw [he, cls] at hs
      exact ((Z.lower p _ hi).rows.solves_iff k _).mp hs

include C var H in
theorem proper_of_indicators (f : SchwartzBruhat (rationalPoints Z.X.G))
    (g : Z.AuxiliaryTests) (hg : Z.compatibleTests g) (ht : Z.matchesTests f g) :
    Z.matchesProper f g := by
  let T := Z.top_of_indicators R var H
  apply (Z.proper_iff_pair R T f g hg ht).mpr
  exact fun e r p hi => (Z.solves_pair_iff_cluster R C T e r p hi).mpr (H.pair e r p hi) _

include var H in
theorem all_mem_transferDomain (x : Z.X.tests.Q) : x ∈ Z.transferDomain := by
  rw [Z.transferDomain_eq_top_iff.mpr (Z.top_of_indicators R var H)]
  exact Submodule.mem_top

/-- A linear choice on the entire source orbital quotient. -/
def indicatorFamily : Z.X.tests.Q →ₗ[ℂ] Z.AuxiliaryTests :=
  (Z.domainTests R C).comp (LinearMap.id.codRestrict Z.transferDomain (Z.all_mem_transferDomain R var H))

theorem indicatorFamily_spec (f : SchwartzBruhat (rationalPoints Z.X.G)) :
    let g := Z.indicatorFamily R C var H (Z.X.tests.classOf f)
    Z.compatibleTests g ∧ Z.matchesTests f g ∧ Z.matchesProper f g := by
  have h := Z.all_mem_transferDomain R var H (Z.X.tests.classOf f)
  have hc := Z.compatible_domainTests R C ⟨_, h⟩
  have ht := Z.domainTests_matches R C f h
  exact ⟨hc, ht, Z.proper_of_indicators R C var H f _ hc ht⟩

include C var in
/-- A pointwise existence hypothesis suffices in the reverse implication,
without any assumed linear dependence of the witnesses on the input. -/
theorem indicators_iff_full_auxiliary : Z.IndicatorConditions R ↔
    ∀ f : SchwartzBruhat (rationalPoints Z.X.G), ∃ g : Z.AuxiliaryTests,
      Z.compatibleTests g ∧ Z.matchesTests f g ∧ Z.matchesProper f g := by
  constructor
  · exact fun h f => ⟨_, Z.indicatorFamily_spec R C var h f⟩
  intro h
  have T : Z.TopExists := by
    intro e f
    obtain ⟨g, _, ht, _⟩ := h f
    exact ⟨_, ht e⟩
  refine ⟨fun e => ((Z.main e).existsMatches_iff_indicators (var e)).mp (T e), ?_⟩
  intro e r p hi
  apply (Z.solves_pair_iff_cluster R C T e r p hi).mp
  intro x
  obtain ⟨f, rfl⟩ := Z.X.tests.kernel.mkQ_surjective x
  obtain ⟨g, hg, ht, hp⟩ := h f
  exact (Z.proper_iff_pair R T f g hg ht).mp hp e r p hi

end LocalFamily
end Langlands.Endoscopy.SimultaneousTransfer
