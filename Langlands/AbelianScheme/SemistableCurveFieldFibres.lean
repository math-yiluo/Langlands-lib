import Langlands.AbelianScheme.SemistableCurveGeometricFibreProof
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! # Reduced connected field fibres of semistable curves -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.SchemeFiberGeometry

/-- Every field-valued base change of a semistable curve is reduced, connected and
one-dimensional. -/
theorem semistableCurve_fieldFibres {X S : Scheme.{u}} {f : X ⟶ S}
    (hf : IsSemistableCurve f) (K : Type u) [Field K] (t : Spec (.of K) ⟶ S) :
    IsReduced (pullback f t) ∧ ConnectedSpace (pullback f t : Scheme.{u}) ∧
      topologicalKrullDim (pullback f t : Scheme.{u}) = 1 := by
  let := hf.1
  let L := AlgebraicClosure K
  let b := Spec.algebraMap K L
  let p := pullback.snd f t
  let e := pullbackLeftPullbackSndIso f t b
  have hr : IsSemistableCurveOverField (pullback.snd f (b ≫ t)) :=
    semistableCurveGeometricFibre S X f hf L (b ≫ t)
  have hs : Surjective b := ⟨fun y ↦ ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ y⟩⟩
  have hpr : Surjective (pullback.fst p b) :=
    MorphismProperty.of_isPullback (P := @Surjective) (IsPullback.of_hasPullback p b).flip hs
  have hd : topologicalKrullDim (pullback p b : Scheme.{u}) =
      topologicalKrullDim (pullback f t : Scheme.{u}) := by
    rw [topologicalKrullDim_eq_iSup_at, topologicalKrullDim_eq_iSup_at]
    calc
      _ = ⨆ z : (pullback p b : Scheme.{u}), topologicalKrullDimAt (pullback.fst p b z) :=
        iSup_congr fun z ↦ topologicalKrullDimAt_isPullback_fieldExtension K L
          (IsPullback.of_hasPullback p b) z
      _ = _ := hpr.surj.iSup_comp _
  have hred' : IsReduced (pullback p b) := by
    let := hr.1
    exact isReduced_of_isOpenImmersion e.hom
  have hred : IsReduced (pullback f t) := by
    let := hred'
    have : Flat p :=
      MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback f t) hf.2.1
    have : IsSchemeTheoreticallyDominant b := .of_isDominant b
    have : QuasiCompact b := by
      dsimp [b, Spec.algebraMap]
      infer_instance
    exact IsSchemeTheoreticallyDominant.isReduced (pullback.fst p b)
  have hc' : ConnectedSpace (pullback p b : Scheme.{u}) :=
    e.hom.homeomorph.connectedSpace_iff.mpr hr.2.1
  have hc : ConnectedSpace (pullback f t : Scheme.{u}) := by
    let := hc'
    exact hpr.surj.connectedSpace (pullback.fst p b).continuous
  refine ⟨hred, hc, ?_⟩
  rw [← hd, e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _]
  exact hr.2.2.1

/-- Semistable curves have geometrically reduced and geometrically connected fibres. -/
theorem semistableCurve_geometricallyReducedConnected {X S : Scheme.{u}} {f : X ⟶ S}
    (hf : IsSemistableCurve f) : GeometricallyReduced f ∧ GeometricallyConnected f := by
  constructor
  · refine ⟨(geometrically_iff_of_isClosedUnderIsomorphisms (P := IsReduced)).2 ?_⟩
    exact fun K _ t ↦ (semistableCurve_fieldFibres hf K t).1
  · refine ⟨(geometrically_iff_of_isClosedUnderIsomorphisms
      (P := fun Y : Scheme.{u} ↦ ConnectedSpace Y)).2 ?_⟩
    exact fun K _ t ↦ (semistableCurve_fieldFibres hf K t).2.1

end Langlands.AbelianScheme
