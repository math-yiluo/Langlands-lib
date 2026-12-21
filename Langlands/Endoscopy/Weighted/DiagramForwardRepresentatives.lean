import Langlands.Endoscopy.Weighted.DiagramForwardRestrictedClasses
import Langlands.Endoscopy.Weighted.DiagramOrbitRefinement

/-! # Representatives common to the two Levi classes and their refinement with the forward Weyl action -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open GroupScheme RationalLie
open scoped _root_.CategoryTheory.MonObj TensorProduct

/-- The compatibility of the projection from the shifted class with
inclusion and the two finite choices of orbit representatives. -/
def DiagramForwardRestrictedShift.CommonRepresentatives
    {F K : Type} [Field F] [Field K] [Algebra F K] [IsGalois F K]
    {m a h b g p n r s : DiagramPinned F K} {L : DiagramLieData m a h b g}
    {I : DiagramInnerData L p} {D : DiagramShiftData I n} {E : DiagramForwardEllipticFace I r}
    (T : DiagramForwardRestrictedShift D E s) (U : Set h.lie) (V : Set s.lie) (W : Set n.lie)
    (Zbar : g.lie) : Prop :=
  let i := Lie.targetMapLinear T.face.incl F
  let j := Lie.targetMapLinear E.face.incl F
  let π := rationalPoints.map T.small.f
  V.Nonempty ∧
  ∃ (Z : s.lie) (ρ : MulAction (rationalPoints s.group) r.lie) (pr : s.lie → r.lie),
    letI := ρ
    T.small.Transports Zbar Z ∧ D.Transports Zbar (i Z) ∧
    (∀ (q : rationalPoints r.group) Y, π q • Y = q • (Y : r.lie)) ∧
    (∀ (q : rationalPoints s.group) X, pr (q • X) = q • pr X) ∧
    (∀ X ∈ V, pr X ∈ E.small.classOf U ∧ T.small.shift Z (pr X) = X ∧
      j (pr X) ∈ I.classOf U ∧ D.shift (i Z) (j (pr X)) = i X) ∧
    ∀ x ∈ V,
      let X := lieClassPoint K s.group x
      Finite (lieClassIndices K s.group x) ∧
      LieOrbitRepresentatives (rationalPoints s.group) V X ∧
      LieOrbitRepresentatives (rationalPoints n.group) W (fun k => i (X k)) ∧
      Finite (Σ k, SCOrbitIndex π (X k)) ∧
      (∀ k, Function.Injective (scOrbitTransporter π (X k))) ∧
      LieOrbitRepresentatives (rationalPoints r.group) (E.small.classOf U)
        (scOrbitPoint π pr X)

/-- The rational representatives in the smaller Levi serve for the larger
shifted class as well. Refining the same family by inverse transporters
gives the simply connected representatives in the smaller covering Levi. -/
def DiagramForwardRepresentativesStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    [Field K] [Algebra F K] [IsAlgClosure F K]
    {m a h b g p n r s : DiagramPinned F K} {L : DiagramLieData m a h b g}
    {I : DiagramInnerData L p} {D : DiagramShiftData I n} {E : DiagramForwardEllipticFace I r}
    (T : DiagramForwardRestrictedShift D E s), IsQuasiSplit r.group →
    ∀ u v w,
    ToralRegular (diagramToralPoint g.datum K (diagramSecondCoordinates K L.C (u, v, w))) →
    ∀ Zbar, IsDiagramCentralLie g.pin w Zbar →
      let U := stableToralClass h.pin (L.barredPoint u v)
      let V := stableToralClass s.pin (T.small.point u v w)
      let W := stableToralClass n.pin (D.point u v w)
      U.Nonempty → T.IdentifiesClasses U Zbar ∧ T.CommonRepresentatives U V W Zbar


end Langlands.Endoscopy.Weighted
