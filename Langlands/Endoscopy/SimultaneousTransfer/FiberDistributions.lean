import Langlands.Endoscopy.SimultaneousTransfer.SingularFiber
import Langlands.HarmonicAnalysis.Distribution.SupportedRestriction

/-! # Descent of the two exceptional row distributions to one closed fiber -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme HarmonicAnalysis HarmonicAnalysis.Distribution
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

namespace LocalMatching
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} {Y V : StableSpace F}
  (A : LocalMatching X Y) (R : RowLaws.{u}) (D : LocalMatching M V)
  (L : SourceLevi X M) (W : TargetLevi Y V)
  (compat : LeviMatching.Compatible L.L W.W A.A D.A) (top : A.rows.ExistsMatches)

local instance fiberTotallyDisconnected (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] : TotallyDisconnectedSpace (rationalPoints G) :=
  Langlands.AlgebraicGeometry.PointTopology.rationalPoint_totallyDisconnectedSpace_of_localField F G.X

/-- Lower matching sum on the normalized constant term, as a distribution
on a fixed singular fiber. No ambient existence input is needed. -/
def lowerDistribution (d : D.N.rows V.E) (hd : ¬ A.N.Strong (W.downPoint d.val.val)) :
    Distribution (A.singularFiber (W.downPoint d.val.val)) :=
  (closedPushforwardSupportedEquiv (A.isClosed_singularFiber _)).symm
    ⟨(D.rows.onClass d).comp ((L.constant R.toDescentLaws).comp X.tests.classOf),
      fun f hf => A.lower_zero_at R D L W compat d hd (A.notMem_activeBoundary_of_vanish f hf)⟩

/-- Stable evaluation of the restriction of the ambient transfer, descended
to the fiber. No lower matching or source Levi data are needed. -/
def restrictionDistribution (d : Regular V.φ) (hd : ¬ A.N.Strong (W.downPoint d.val)) :
    Distribution (A.singularFiber (W.downPoint d.val)) :=
  (closedPushforwardSupportedEquiv (A.isClosed_singularFiber _)).symm
    ⟨(V.tests.eval d).comp ((W.restrict R.toDescentLaws).comp
      ((A.transfer R.toDescentLaws top).comp X.tests.classOf)),
      fun f hf => A.restrict_zero_at R W
        (x := X.tests.classOf f) (y := A.transfer R.toDescentLaws top (X.tests.classOf f))
        (fun j => (A.isTransfer R.toDescentLaws top).eval_apply j _) d hd
        (A.notMem_activeBoundary_of_vanish f hf)⟩

theorem lowerDistribution_apply (d : D.N.rows V.E) (hd : ¬ A.N.Strong (W.downPoint d.val.val))
    (f : SchwartzBruhat (rationalPoints X.G)) :
    A.lowerDistribution R D L W compat d hd
      (SchwartzBruhat.restrictClosed (A.isClosed_singularFiber _) f) =
      D.rows.onClass d (L.constant R.toDescentLaws (X.tests.classOf f)) := by
  rw [lowerDistribution, closedPushforwardSupportedEquiv_symm_apply_restrictClosed]
  rfl

theorem restrictionDistribution_apply (d : Regular V.φ) (hd : ¬ A.N.Strong (W.downPoint d.val))
    (f : SchwartzBruhat (rationalPoints X.G)) :
    A.restrictionDistribution R W top d hd
      (SchwartzBruhat.restrictClosed (A.isClosed_singularFiber _) f) =
      V.tests.eval d (W.restrict R.toDescentLaws
        (A.transfer R.toDescentLaws top (X.tests.classOf f))) := by
  rw [restrictionDistribution, closedPushforwardSupportedEquiv_symm_apply_restrictClosed]
  rfl

/-- Comparison on all lower rows is equivalent to equality of distributions
only over non-strong projections, on the singular fibers themselves. -/
theorem solves_iff_fiber_distributions :
    (∀ x : X.tests.Q, D.rows.Solves (L.constant R.toDescentLaws x)
      (W.restrict R.toDescentLaws (A.transfer R.toDescentLaws top x))) ↔
    ∀ (d : D.N.rows V.E) (hd : ¬ A.N.Strong (W.downPoint d.val.val)),
      A.restrictionDistribution R W top d.val hd = A.lowerDistribution R D L W compat d hd := by
  constructor
  · intro h d hd
    apply (closedPushforwardSupportedEquiv (A.isClosed_singularFiber _)).injective
    rw [restrictionDistribution, lowerDistribution, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    apply LinearMap.ext
    exact fun f => h (X.tests.classOf f) d
  · intro h x d
    by_cases hd : A.N.Strong (W.downPoint d.val.val)
    · exact A.restrict_at_strong R D L W compat
        (fun j => (A.isTransfer R.toDescentLaws top).eval_apply j x) d hd
    obtain ⟨f, rfl⟩ := X.tests.kernel.mkQ_surjective x
    have he := A.restrictionDistribution_apply R W top d.val hd f
    rw [h d hd, A.lowerDistribution_apply] at he
    exact he.symm

include compat in
/-- The entire germ of lower sums for ambient constant terms is independent
of the extension of a fiber test, even without an ambient transfer. -/
theorem lower_eventually_eq (d : D.N.rows V.E) (hd : ¬ A.N.Strong (W.downPoint d.val.val))
    {f f' : SchwartzBruhat (rationalPoints X.G)}
    (he : Set.EqOn f f' (A.singularFiber (W.downPoint d.val.val))) :
    ∀ᶠ b : D.N.rows V.E in 𝓝 d, D.rows.onClass b (L.constant R.toDescentLaws (X.tests.classOf f)) =
      D.rows.onClass b (L.constant R.toDescentLaws (X.tests.classOf f')) := by
  let x := X.tests.classOf (f - f')
  have hn : W.downPoint d.val.val ∉ closure (A.activeLocus x) := fun h =>
    A.notMem_activeBoundary_of_vanish (z := W.downPoint d.val.val) (f - f')
      (fun _ hp => sub_eq_zero.mpr (he hp)) ⟨h, hd⟩
  have ht := ((W.continuous_downPoint.comp continuous_subtype_val).comp continuous_subtype_val).tendsto d
  obtain ⟨k, hk⟩ := M.tests.kernel.mkQ_surjective (L.constant R.toDescentLaws x)
  change M.tests.classOf k = L.constant R.toDescentLaws x at hk
  filter_upwards [ht.eventually (isClosed_closure.isOpen_compl.eventually_mem hn)] with b hb
  have hz : D.rows.onClass b (L.constant R.toDescentLaws x) = 0 := by
    rw [← hk, D.rows.onClass_apply]
    by_contra ne
    exact hb (A.closure_of_lower R D L W compat hk.symm b (D.active_of_ne ne))
  simpa only [x, map_sub, sub_eq_zero] using hz

end LocalMatching
end Langlands.Endoscopy.SimultaneousTransfer
