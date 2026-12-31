import Langlands.Stabilization.Ordinary.Spectral.SourceSection
import Langlands.Stabilization.Ordinary.Spectral.SourcePartition
import Langlands.Stabilization.Ordinary.Spectral.MinimalProducts

/-! # Rational orbits in a regular stable class at one free height -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2300000

open CategoryTheory MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Classical Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected
open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.BaseChange
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted

namespace Langlands.Stabilization.Ordinary.Spectral

open CentralTranslation

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (C : SourceCentre X)
  (hα : X.α = Iso.refl X.G)

variable (H : SourceHeight X) (R : StableSource X) (a : SourceFreeHeight C)

/-- Regular stable classes represented at a prescribed free height. -/
abbrev SourceFibreIndex := {p : Regular X.α // sourceFreeClass C p.val = a}

/-- Ordinary orbital evaluation for a rational representative in a regular
stable class. The height condition is imposed on the class index. -/
def sourceFibreRow (p : SourceFibreIndex C a) (r : (R.classes p.val).reps) :
    C.compactTests →ₗ[ℂ] ℂ :=
  (H.ordinary.eval r.val).comp (C.values.comp C.includeCompact)

theorem sourceFreeCut_eq_self (f : C.compactTests)
    (hf : ∀ x, sourceFreeClass C x ≠ a → f.val.val x = 0) : sourceFreeCut C hα a f = f := by
  refine Subtype.ext (Subtype.ext (funext fun x => ?_))
  rw [sourceFreeCut_apply]
  split
  · rfl
  · next h => exact (hf x h).symm

include hα in
theorem sourceFreeClass_of_height {x y : rationalPoints X.G}
    (h : (twistedHeight X.α).height x = (twistedHeight X.α).height y) :
    sourceFreeClass C x = sourceFreeClass C y := by
  apply congrArg (sourceFreeProjection C)
  unfold sourceHeightClass
  rw [← ordinaryLogEquiv_height _ hα x, ← ordinaryLogEquiv_height _ hα y]
  exact congrArg (fun t => QuotientAddGroup.mk' _ (ordinaryLogEquiv X.D.reductive hα t)) h

theorem sourceEval_freeCut (E : H.Evaluations) (p : Regular X.α) (f : C.compactTests) :
    E.eval p (C.values (C.includeCompact (sourceFreeCut C hα a f))) =
      if sourceFreeClass C p.val = a then E.eval p (C.values (C.includeCompact f)) else 0 := by
  let D := twistedHeight X.α
  have he : D.slice (D.height p.val) (sourceFreeCut C hα a f).val =
      if sourceFreeClass C p.val = a then D.slice (D.height p.val) f.val else 0 := by
    apply Subtype.ext
    funext x
    change point (D.height p.val) (D.height x) * (sourceFreeCut C hα a f).val.val x = _
    rw [sourceFreeCut_apply]
    by_cases hx : D.height x = D.height p.val
    · rw [sourceFreeClass_of_height C hα hx]
      split
      · rfl
      · exact mul_zero _
    · by_cases hp : sourceFreeClass C p.val = a
      · rw [ite_eq_left hp]
        change _ = point (D.height p.val) (D.height x) * f.val.val x
        simp [point, hx]
      · rw [ite_eq_right hp]
        simp [point, hx]
  rw [C.eval_values E, C.eval_values E]
  change SourceCentre.testRow E p (D.slice (D.height p.val) (sourceFreeCut C hα a f).val) = _
  rw [he, apply_ite (SourceCentre.testRow E p), map_zero]
  rfl

theorem sourceFibre_height (p : Regular X.α) (r : (R.classes p).reps) :
    H.height (H.parameter.index r.val) = H.height (H.parameter.index p) := by
  exact congrArg H.height ((H.param.classes p.val r.val.val (X.D.model p).semisimple
    (X.D.model r.val).semisimple).mpr ((R.classes p).stable r.val r.property)).symm

theorem sourceFibreRow_freeCut (p : SourceFibreIndex C a) (r : (R.classes p.val).reps)
    (f : C.compactTests) : sourceFibreRow C H R a p r (sourceFreeCut C hα a f) =
      sourceFibreRow C H R a p r f := by
  have h : (twistedHeight X.α).height r.val.val = (twistedHeight X.α).height p.val.val :=
    (H.factors r.val).trans ((sourceFibre_height H R p.val r).trans (H.factors p.val).symm)
  have hc := (sourceFreeClass_of_height C hα h).trans p.property
  exact (sourceEval_freeCut C hα H a H.ordinary r.val f).trans (ite_eq_left hc)

theorem sourceFibreRow_sum (p : SourceFibreIndex C a) (f : C.compactTests) :
    (∑ r, sourceFibreRow C H R a p r) f =
      (H.stable R).eval p.val (C.values (C.includeCompact f)) := by
  let g := C.values (C.includeCompact f)
  have hs : stableRow X.tests (sourceRows X R) p.val =
      ∑ r ∈ (R.classes p.val).reps, X.tests.eval r := by
    simp only [stableRow, sourceRows, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    erw [Finsupp.linearCombination_single, one_smul]
  change _ = stableRow X.tests (sourceRows X R) p.val
    (SourceHeight.sourceComponent X (H.height (H.parameter.index p.val)) g)
  erw [hs, LinearMap.sum_apply, LinearMap.sum_apply, ← Finset.sum_attach (R.classes p.val).reps]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← sourceFibre_height H R p.val r]
  rfl

variable {Idx : Type*} {Y : Idx → Type} (φ : ∀ i, Y i → Distribution (rationalPoints X.G))
  (s : Set Idx)

theorem nullPiece_sourceWindow :
    MinimalProducts.nullPiece (E := ↥C.compactTests) (sourceWindow C hα a φ s)
      (Set.range fun p => ∑ r, sourceFibreRow C H R a p r) =
    sourceWindow C hα a φ s ⊓ sourceStableNull C hα R := by
  ext f
  simp only [MinimalProducts.nullPiece, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    Set.forall_mem_range, sourceFibreRow_sum, mem_sourceStableNull C hα H R]
  refine and_congr_right fun hf => ⟨?_, fun h p => h p.val⟩
  intro h p
  by_cases hp : sourceFreeClass C (p : Regular X.α).val = a
  · exact h ⟨p, hp⟩
  · have he := sourceEval_freeCut C hα H a (H.stable R) p f
    rw [sourceFreeCut_eq_self C hα a f hf.1, ite_eq_right hp] at he
    exact he

end Langlands.Stabilization.Ordinary.Spectral
