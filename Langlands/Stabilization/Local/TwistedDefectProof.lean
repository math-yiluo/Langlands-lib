import Langlands.Stabilization.Local.TwistedDefect
import Langlands.Stabilization.Local.TwistedNormalizationProof
import Langlands.Stabilization.Local.TwistedStableBoundProof
import Langlands.Stabilization.Local.TwistedParametersProof
import Langlands.Stabilization.Local.TwistedBoundsProof
import Langlands.Stabilization.Local.TwistedLinksProof
import Langlands.Stabilization.Local.TwistedPatchingProof
import Langlands.Stabilization.Local.TwistedDimensionProof
import Langlands.Stabilization.Local.TwistedSupportProof
import Langlands.Stabilization.Local.TwistedDetectionProof
import Langlands.Stabilization.Local.TwistedEquisingularProof
import Langlands.Stabilization.Local.TwistedGermProof
import Langlands.Stabilization.Local.EpsilonPatchProof
import Langlands.Stabilization.Local.EpsilonEvaluationProof
import Langlands.Stabilization.Local.Weighted.WeightedQuotientProof

/-! # Single-coordinate evaluation and detection of the kernel -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
open Classical
attribute [local instance] twistedPointTotallyDisconnected

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}
  {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
  {G : N → SourceSpace F} {S : LinkData C (fun g => chart (G g))}
  {A : StableCoordinates M}

private theorem bounds_of_rows (R : GeometricRows.{v} S A) :
    ∃ H : BoundData.{v} S A.param.P, H.labels.target = R.target := by
  obtain ⟨B, hb⟩ := (twistedParameters C.E A.param.P R.target R.matching).1
  refine ⟨⟨R.ambient, ?_, B, R.compactRows, ?_, R.individual⟩, hb⟩
  · intro p g f
    let D := R.log g
    have ht := twistedNormalization D.H _ D.e D.c D.aligned
    refine (R.weighted p g f ht.1).trans ?_
    have he := ht.2.2.2.1 ht.1 ⟨p.val, (R.ambient g).regular p.property⟩ f
    exact he.trans (by rw [D.unit, Complex.ofReal_one, one_mul])
  · intro i
    exact (twistedStableBound (F := F)).2 _ _ (R.recursive i)

private theorem transferred (i : C.E.Idx) (d : stableGeom (C.E.levi i).Y) :
    singleTransfer C i d ∈ sourceGeom M ∧
    C.E.integral C.stable (singleTransfer C i d) =
      (C.E.ambient i).individual (C.stable i) d.val := by
  let a := fun i => (C.E.levi i).entry
  let U := fun i => stableGeom (C.E.levi i).Y
  have ht : C.E.transfer (Pi.single i d) = singleTransfer C i d :=
    weightedFamilySum_single a U (fun i => (a i).transfer.dualMap) i d
  have him : LinearMap.range C.E.transfer = sourceGeom M := C.E.image
  refine ⟨him.le ⟨_, ht⟩, ?_⟩
  rw [← ht]
  let I := fun i => (C.E.ambient i).individual (C.stable i)
  exact (endoscopicIntegral_transfer a U I C.descends (Pi.single i d : C.E.inputs)).trans
    (weightedFamilySum_single a U I i d)

private theorem individual_eq (i : C.E.Idx) (d : stableGeom (C.E.levi i).Y) (f : X.tests.Q) :
    individualDefect C i d f = C.E.integral C.stable (singleTransfer C i d) f -
      C.invariant.integral (singleTransfer C i d) f := by
  rw [(transferred i d).2]
  rfl

private theorem on_fibre (B : LeviParameters C.E A.param.P) (y : A.param.T)
    (i : C.E.Idx) (d : stableGeom (C.E.levi i).Y)
    (h : StableSupport (C.E.levi i).Y d ((B.target i).value ⁻¹' {y})) :
    singleTransfer C i d ∈ sourceOver M (A.param.fibre y) := by
  have hf (s : rationalPoints M.G) (hs : TwistedSemisimple M.α s) :
      s ∈ A.param.fibre y ↔ A.param.P.value s ∈ ({y} : Set A.param.T) :=
    ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
  rw [sourceOver_eq M A.param.P A.param.jordan (A.reps y) hf]
  exact ((sourceTests M.d A.param.P).transpose (stableTests (C.E.levi i).Y.s (B.target i))
    (Set.finite_singleton y) (C.E.levi i).entry.transfer (B.respects i) ⟨d.val, h⟩).property

private theorem transfer_sum (d : C.E.inputs) :
    C.E.transfer d = ∑ i, singleTransfer C i (d i) :=
  weightedFamilySum_apply (fun i => (C.E.levi i).entry)
    (fun i => stableGeom (C.E.levi i).Y) (G := M.tests)
    (fun i => (C.E.levi i).entry.transfer.dualMap) d

set_option maxHeartbeats 1400000 in
theorem twistedDefect : TwistedDefectStatement.{v} := by
  intro F _ _ _ _ _ X M t L C N _ _ _ _ G S A B R I J hi hj h f
  obtain ⟨H, ht⟩ := bounds_of_rows R
  have hexp : Expansions twistedDimension C I J A B := by
    intro y
    obtain ⟨z, hz⟩ := h y
    exact ⟨z, hz (twistedDimension A.coord y).1 (twistedDimension B.coord z).1⟩
  have away := (twistedBounds (by
    intro F' _ _ _ _ _ X' M' L' D
    have a := twistedArthur.{v,0,0} D
    refine ⟨a.1, a.2.1, a.2.2.1, ?_⟩
    intro T' _ U' _ P' Q' r hr hp f
    obtain ⟨K, hk, he⟩ := a.2.2.2.2 P' Q' r hr hp f
    exact ⟨K, hk, fun p h => (he p h).1⟩) twistedLift twistedLinks S A.param.P H).2.2.2
    A.coord B.coord id (fun _ hk => hk) (fun _ => rfl)
  obtain ⟨_, rep, fibre, geom⟩ := twistedPatching twistedDimension twistedSupport
    twistedDetection twistedEquisingular twistedGerm (Epsilon.detection orbitalQuotient)
    Epsilon.evaluation C I J hi hj A B hexp _ away
  have hf (y : A.param.T) (i : C.E.Idx) (d : stableGeom (C.E.levi i).Y)
      (hd : StableSupport (C.E.levi i).Y d ((R.target i).value ⁻¹' {y})) :
      singleTransfer C i d ((sourceChart M).component (A.height y) (epsilon C B.coord f)) =
        individualDefect C i d f.val := by
    rw [← ht] at hd
    exact (fibre y _ (on_fibre (A := A) (C := C) H.labels y i d hd) f).trans
      (individual_eq i d f.val).symm
  have h₁ : epsilon C B.coord f = 0 → ∀ δ ∈ sourceGeom M,
      C.E.integral C.stable δ f.val = C.invariant.integral δ f.val := by
    intro hz δ hδ
    have he := (geom δ hδ).2 f
    rw [hz, map_zero] at he
    exact sub_eq_zero.mp he.symm
  have h₂ : (∀ δ ∈ sourceGeom M, C.E.integral C.stable δ f.val =
      C.invariant.integral δ f.val) → ∀ i d, individualDefect C i d f.val = 0 := by
    intro he i d
    rw [individual_eq, he _ (transferred i d).1, sub_self]
  have h₃ : (∀ (p : L.L.regular) i (d : stableGeom (C.E.levi i).Y),
      StableSupport (C.E.levi i).Y d ((R.target i).value ⁻¹' {A.coord.index p.val}) →
        individualDefect C i d f.val = 0) → epsilon C B.coord f = 0 := by
    intro he
    symm
    apply rep.2.1 f 0
    intro x hx
    let p : L.L.regular := ⟨x, hx⟩
    obtain ⟨d, hd, hs⟩ := (twistedLift C.E A.param.P H.labels).2 p
    rw [ht] at hs
    change (sourceChart M).almost.eval p.val 0 =
      (C.E.integral C.stable - C.invariant.integral) (M.tests.eval p.val) f.val
    rw [map_zero, ← hd, transfer_sum, map_sum, LinearMap.sum_apply]
    symm
    exact Finset.sum_eq_zero fun i _ =>
      (individual_eq i (d i) f.val).symm.trans (he p i (d i) (hs i))
  exact ⟨hf, ⟨h₁, fun he => h₃ fun _ i d _ => h₂ he i d⟩,
    ⟨fun hz => h₂ (h₁ hz), fun he => h₃ fun _ i d _ => he i d⟩,
    ⟨fun hz _ i d _ => h₂ (h₁ hz) i d, h₃⟩⟩

end Langlands.Stabilization.Local.Twisted
