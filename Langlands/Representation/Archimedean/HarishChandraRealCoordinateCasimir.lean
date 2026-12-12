import Langlands.Analysis.ManifoldTestCoordinatePullback
import Langlands.Representation.Archimedean.HarishChandraCasimirTrace
import Langlands.Representation.Archimedean.HarishChandraEllipticCoordinateEquation

noncomputable section

open Function Set TopologicalSpace
open scoped ContDiff Distributions Manifold

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Analysis.ManifoldTestFunction Langlands.Geometry.Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

local notation "𝔤" => GroupLieAlgebra I G
local notation "Test" => ManifoldTestFunction I G

/-- Real left regular directional derivatives preserve real-valuedness. -/
theorem leftRegularTestDerivative_im_eq_zero (X : 𝔤) (f : Test)
    (hf : ∀ g, (f.val g).im = 0) (g : G) : ((leftRegularTestDerivative I X f).val g).im = 0 := by
  let k (y : G) := y⁻¹ * g
  let q := f.val ∘ k
  have hq : MDifferentiableAt I 𝓘(ℝ, ℂ) q 1 :=
    (f.contMDiff.comp ((contMDiff_inv I ∞).mul contMDiff_const)).mdifferentiable (by simp) 1
  have h := (Complex.imCLM.hasFDerivAt.hasMFDerivAt.comp 1 hq.hasMFDerivAt).mfderiv
  have heq : Complex.imCLM ∘ q = fun _ => 0 := funext fun y => hf (k y)
  rw [heq, mfderiv_const] at h
  have hX := DFunLike.congr_fun h X
  rw [leftRegularTestDerivative_apply, leftRegularDirectionalValue_eq]
  exact hX.symm

variable [FiniteDimensional ℝ E] [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

/-- The Casimir test action preserves real-valuedness. -/
theorem leftCasimirTestAction_im_eq_zero (hclass : IsHarishChandraClass (G := G) I) (f : Test)
    (hf : ∀ g, (f.val g).im = 0) (g : G) : ((leftCasimirTestAction I hclass f).val g).im = 0 := by
  let b := Module.finBasis ℝ 𝔤
  let d := (harishChandraInvariantForm I hclass).dualBasis
    (harishChandraInvariantForm_nondegenerate I hclass) b
  rw [leftCasimirTestAction_eq_sum I hclass b f]
  change Complex.imLm (((∑ i, leftRegularTestDerivative I (b i)
    (leftRegularTestDerivative I (d i) f) : Test) : G → ℂ) g) = 0
  rw [Submodule.coe_sum, Finset.sum_apply, map_sum]
  exact Finset.sum_eq_zero fun i _ =>
    leftRegularTestDerivative_im_eq_zero I (b i) (leftRegularTestDerivative I (d i) f)
      (leftRegularTestDerivative_im_eq_zero I (d i) f hf) g

variable [T2Space G]
  (x : G) (e : OpenPartialHomeomorph F G)
  (hx : e.target ⊆ (extChartAt I x).source)
  (he : ContMDiffOn 𝓘(ℝ, F) I ∞ e e.source)
  (hs : ContMDiffOn I 𝓘(ℝ, F) ∞ e.symm e.target)

local notation "Ω" => localCoordinateDomain I x e

omit [FiniteDimensional ℝ E] in
/-- Extend a real coordinate test as a complex manifold test. -/
def ofRealLocalCoordinates (u : 𝓓(Ω, ℝ)) : Test :=
  ofLocalCoordinates I x e hs (TestFunction.postcompCLM Complex.ofRealCLM u)

omit [FiniteDimensional ℝ E] in
include hx in
theorem ofRealLocalCoordinates_apply (u : 𝓓(Ω, ℝ)) {p : F} (hp : p ∈ e.source) :
    (ofRealLocalCoordinates I x e hs u).val (e p) = (u p : ℂ) := by
  rw [ofRealLocalCoordinates, ofLocalCoordinates_apply_of_mem I x e hx hs _ (e.map_source hp),
    e.left_inv hp]
  rfl

omit [FiniteDimensional ℝ E] in
include hx in
theorem ofRealLocalCoordinates_im_eq_zero (u : 𝓓(Ω, ℝ)) (g : G) :
    ((ofRealLocalCoordinates I x e hs u).val g).im = 0 := by
  by_cases hg : g ∈ e.target
  · rw [ofRealLocalCoordinates, ofLocalCoordinates_apply_of_mem I x e hx hs _ hg]
    rfl
  · rw [ofRealLocalCoordinates, ofLocalCoordinates_apply_of_notMem I x e hs _ hg]
    rfl

omit [FiniteDimensional ℝ E] in
include hx in
theorem tsupport_ofRealLocalCoordinates_subset (u : 𝓓(Ω, ℝ)) :
    tsupport (ofRealLocalCoordinates I x e hs u : G → ℂ) ⊆ e '' tsupport (u : F → ℝ) := by
  let v : 𝓓(Ω, ℂ) := TestFunction.postcompCLM Complex.ofRealCLM u
  have hv : tsupport (v : F → ℂ) ⊆ tsupport (u : F → ℝ) := by
    apply closure_mono
    intro p hp hzero
    exact hp (show (u p : ℂ) = 0 by rw [show u p = 0 from hzero, Complex.ofReal_zero])
  exact (tsupport_ofLocalCoordinates_subset I x e hx hs v).trans (image_mono hv)

include hx in
private theorem tsupport_leftCasimirTestAction_ofRealLocalCoordinates
    (hclass : IsHarishChandraClass (G := G) I) (u : 𝓓(Ω, ℝ)) :
    tsupport (leftCasimirTestAction I hclass (ofRealLocalCoordinates I x e hs u) : G → ℂ) ⊆ e.target :=
  (tsupport_leftRegularTestEnvelopingAction_subset I (harishChandraCasimir I hclass) _).trans
    ((tsupport_ofRealLocalCoordinates_subset I x e hx hs u).trans
      (image_subset_iff.mpr fun _ hp => e.map_source (u.tsupport_subset hp).1))

/-- Transport the Casimir of an extended real test back to real chart tests. -/
def realLocalCoordinateCasimirTest (hclass : IsHarishChandraClass (G := G) I) (u : 𝓓(Ω, ℝ)) :
    𝓓(Ω, ℝ) :=
  TestFunction.postcompCLM Complex.reCLM (localCoordinatesPullback I x e hx he
    (leftCasimirTestAction I hclass (ofRealLocalCoordinates I x e hs u))
    (tsupport_leftCasimirTestAction_ofRealLocalCoordinates I x e hx hs hclass u))

theorem realLocalCoordinateCasimirTest_apply (hclass : IsHarishChandraClass (G := G) I)
    (u : 𝓓(Ω, ℝ)) {p : F} (hp : p ∈ e.source) :
    realLocalCoordinateCasimirTest I x e hx he hs hclass u p =
      ((leftCasimirTestAction I hclass (ofRealLocalCoordinates I x e hs u)).val (e p)).re := by
  change (localCoordinatesPullback I x e hx he _ _ p).re = _
  rw [localCoordinatesPullback_apply_of_mem I x e hx he _ _ hp]

theorem ofRealLocalCoordinates_realLocalCoordinateCasimirTest
    (hclass : IsHarishChandraClass (G := G) I) (u : 𝓓(Ω, ℝ)) :
    ofRealLocalCoordinates I x e hs (realLocalCoordinateCasimirTest I x e hx he hs hclass u) =
      leftCasimirTestAction I hclass (ofRealLocalCoordinates I x e hs u) := by
  let f := ofRealLocalCoordinates I x e hs u
  let C := leftCasimirTestAction I hclass f
  let w := localCoordinatesPullback I x e hx he C
    (tsupport_leftCasimirTestAction_ofRealLocalCoordinates I x e hx hs hclass u)
  have hw (p : F) : (w p).im = 0 := by
    by_cases hp : p ∈ e.source
    · rw [show w p = C.val (e p) from localCoordinatesPullback_apply_of_mem I x e hx he C _ hp]
      exact leftCasimirTestAction_im_eq_zero I hclass f
        (ofRealLocalCoordinates_im_eq_zero I x e hx hs u) (e p)
    · rw [w.zero_on_compl (fun h => hp h.1)]
      rfl
  have heq : TestFunction.postcompCLM Complex.ofRealCLM (TestFunction.postcompCLM Complex.reCLM w) = w := by
    ext p
    change ((w p).re : ℂ) = w p
    exact Complex.ext rfl (hw p).symm
  change ofLocalCoordinates I x e hs
    (TestFunction.postcompCLM Complex.ofRealCLM (TestFunction.postcompCLM Complex.reCLM w)) = C
  rw [heq]
  exact ofLocalCoordinates_localCoordinatesPullback I x e hx he hs C _

end Langlands.Archimedean
