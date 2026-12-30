import Langlands.Stabilization.Local.TwistedRegularTransfer
import Langlands.Stabilization.Local.TwistedRegularSpanProof
import Langlands.Stabilization.Local.TwistedMeasuredDefectProof
import Langlands.Stabilization.Local.TwistedParametersProof
import Langlands.Stabilization.Local.TwistedMeasuredDescentProof
import Langlands.Stabilization.Local.EpsilonEvaluationProof

/-! # Lifting the regular space and pairing the theta difference -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe v w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}
  {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
  {G : N → SourceSpace F} {U : ∀ g, SourceLevi (G g) M}
  {D : PointFamily.{v} U} {S : CompactSystem (fun g => (G g).tests)}
  {H : PointLaws D S} {P : PointMeasures D} {O : OrdinaryMaps H}
  {A : StableCoordinates M}

namespace MeasuredPair
variable (R : MeasuredPair.{v,w} C A P O)

private theorem regular_lift (d : sourceGeom M) (hd : d.val ∈ regularGeom L) :
    ∃ W : Set A.param.T, W.Finite ∧
      W ⊆ Set.range (fun p : L.L.regular => A.coord.index p.val) ∧
      ∃ b : C.E.inputs, C.E.transfer b = d.val ∧
        ∀ i, StableSupport (C.E.levi i).Y (b i) ((R.labels i).value ⁻¹' W) := by
  obtain ⟨s, hs, ho⟩ := hd
  let W := (fun p : L.L.regular => A.coord.index p.val) '' s
  have hw : W.Finite := hs.image _
  refine ⟨W, hw, Set.image_subset_range _ _, ?_⟩
  apply ((twistedParameters C.E A.param.P R.labels R.matching).2 W hw d.val).mp
  refine ⟨d.property, fun f hf => ho f ?_⟩
  rintro x ⟨p, hp, g, -, rfl⟩
  exact hf _ ⟨p, hp, (A.param.P.invariant g p.val.val).symm⟩

private theorem split_on_span (d : sourceGeom M)
    (hd : d ∈ Submodule.span ℂ (regularEvaluations L)) :
    Function.HasFiniteSupport (fun a => d.val.comp ((sourceChart M).component a)) ∧
    ∀ f, C.E.integral C.stable d.val f - C.invariant.integral d.val f =
      R.link.compact d.val f - P.compact S ⊤ d (R.top f) +
        (∑ᶠ a, d.val.comp ((sourceChart M).component a)) (R.difference f) := by
  obtain ⟨⟨B, hb⟩, laws⟩ := Epsilon.evaluation (chart M) A.coord.index A.coord.param
  have hg := (twistedSupport (Epsilon.exceptional ordinaryShalikaLaws) A.coord).1.le d.property
  obtain ⟨fin, he, _⟩ := (laws B hb).2 d.val hg
  refine ⟨fin, fun f => ?_⟩
  refine Eq.trans ?_ (congrArg (fun v => R.link.compact d.val f - P.compact S ⊤ d (R.top f) +
    v (R.difference f)) he)
  let i := (sourceGeom M).subtype
  let left := ((C.E.integral C.stable - C.invariant.integral).flip f).comp i
  let right := (R.link.compact.flip f).comp i - (P.compact S ⊤).flip (R.top f) +
    (B.flip (R.difference f)).comp i
  have sub : Submodule.span ℂ (regularEvaluations L) ≤ LinearMap.ker (left - right) := by
    apply Submodule.span_le.mpr
    rintro e ⟨p, hp⟩
    obtain ⟨h, eq⟩ := (twistedMeasuredDefect R).1 p
    have ep : e = ⟨M.tests.eval p.val, h⟩ := Subtype.ext hp
    rw [ep]
    apply LinearMap.mem_ker.mpr
    apply sub_eq_zero.mpr
    change regularRow C f p = R.correction p h f + B (M.tests.eval p.val) (R.difference f)
    exact (eq f).trans (congrArg (fun v => R.correction p h f + v (R.difference f))
      ((laws B hb).1 p.val).symm)
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (sub hd))

private theorem difference_zero (h : R.thetaE = R.theta) (f : X.tests.Q) :
    R.difference f = 0 := by
  unfold difference
  rw [LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
  change R.theta f - R.thetaE f = 0
  rw [h, sub_self]

end MeasuredPair

theorem twistedRegularTransfer : TwistedRegularTransferStatement.{v,w} := by
  intro tr ch F _ _ _ _ _ X M t L C N _ _ _ _ G U D S H P O A R
  obtain ⟨J, hj, _, link, _⟩ := twistedMeasuredDescent A.param.P R.matching R.link
  have sp := (twistedRegularSpan.{v,w} tr ch L P R.presentation).1
  have detail (d : sourceGeom M) (hd : d.val ∈ regularGeom L)
      (b : C.E.inputs) (hc : R.labels.Carries R.locus b) (ht : C.E.transfer b = d.val) (f) :
      C.E.integral C.stable d.val f - C.invariant.integral d.val f =
        C.E.weighted J b f - P.compact S ⊤ d (R.top f) +
          (∑ᶠ a, d.val.comp ((sourceChart M).component a)) (R.difference f) := by
    rw [link b hc, ht]
    exact (R.split_on_span d ((sp d).mp hd)).2 f
  refine ⟨J, hj, fun d hd => ⟨R.regular_lift d hd,
    (R.split_on_span d ((sp d).mp hd)).1, detail d hd⟩, ?_⟩
  intro hθ
  rw [EndoscopicWeightedIdentityRegular, ((sourceStabilityLaws M X).2.2 _ _).1]
  constructor
  · intro h d hd b hc ht
    apply LinearMap.ext
    intro f
    have e := detail d hd b hc ht f
    rw [h d.val hd, sub_self, R.difference_zero hθ, map_zero, add_zero] at e
    exact sub_eq_zero.mp e.symm
  · intro h δ hδ
    let d : sourceGeom M := ⟨δ, ((sourceStabilityLaws M X).1 L).1 hδ⟩
    obtain ⟨W, hw, hreg, b, ht, hs⟩ := R.regular_lift d hδ
    have keep : W ⊆ R.locus := by
      intro y hy
      obtain ⟨p, rfl⟩ := hreg hy
      exact R.regular p
    have hc : R.labels.Carries R.locus b := fun i => ⟨W, hw, keep, hs i⟩
    apply LinearMap.ext
    intro f
    have e := detail d hδ b hc ht f
    rw [h d hδ b hc ht, LinearMap.comp_apply, LinearEquiv.coe_coe, sub_self,
      R.difference_zero hθ, map_zero, add_zero] at e
    exact sub_eq_zero.mp e

end Langlands.Stabilization.Local.Twisted
