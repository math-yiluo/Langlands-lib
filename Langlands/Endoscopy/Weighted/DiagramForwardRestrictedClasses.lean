import Langlands.Endoscopy.Weighted.DiagramForwardShiftRestriction
import Langlands.Endoscopy.Weighted.LeviLieClasses
import Langlands.Endoscopy.Weighted.RegularToralStabilizer

/-! # The rational class map for the elliptic covering Levi with the forward Weyl action -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open GroupScheme RationalLie
open scoped _root_.CategoryTheory.MonObj TensorProduct

/-- Conjugation by the groups downstairs is tested via the two equivariant
central shifts. Every transporter between smaller points comes from the
smaller Levi, and every larger orbit is met. -/
def DiagramForwardRestrictedShift.IdentifiesClasses
    {F K : Type} [Field F] [Field K] [Algebra F K]
    {m a h b g p n r s : DiagramPinned F K} {L : DiagramLieData m a h b g}
    {I : DiagramInnerData L p} {D : DiagramShiftData I n} {E : DiagramForwardEllipticFace I r}
    (T : DiagramForwardRestrictedShift D E s) (U : Set h.lie) (Zbar : g.lie) : Prop :=
  let C := E.small.classOf U
  let B := I.classOf U
  let j := Lie.targetMapLinear E.face.incl F
  let i := Lie.targetMapLinear T.face.incl F
  let inc := rationalPoints.map T.face.incl
  C.Nonempty ∧ Set.MapsTo j C B ∧
  ∃ Z, T.small.Transports Zbar Z ∧ D.Transports Zbar (i Z) ∧
    let f := T.small.shift Z
    let d := D.shift (i Z)
    (∀ X, i (f X) = d (j X)) ∧
    (∀ X ∈ C, ∀ X' ∈ C, ∀ k : rationalPoints n.group,
      k • d (j X) = d (j X') ↔
        ∃ l : rationalPoints s.group, inc l = k ∧ l • f X = f X') ∧
    (∀ Y ∈ B, ∃ X ∈ C, ∃ k : rationalPoints n.group, k • d (j X) = d Y) ∧
    ∀ (J : Type) (X : J → r.lie),
      LieOrbitRepresentatives (rationalPoints s.group) (f '' C) (fun l => f (X l)) →
      LieOrbitRepresentatives (rationalPoints n.group) (d '' B) (fun l => d (j (X l)))

/-- The map in (4) on the covering Lie algebras. -/
def DiagramForwardRestrictedClassesStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {m a h b g p n r s : DiagramPinned F K} {L : DiagramLieData m a h b g}
    {I : DiagramInnerData L p} {D : DiagramShiftData I n} {E : DiagramForwardEllipticFace I r}
    (T : DiagramForwardRestrictedShift D E s),
    IsQuasiSplit r.group →
    ∀ u v w,
    ToralRegular (diagramToralPoint g.datum K (diagramSecondCoordinates K L.C (u, v, w))) →
    ∀ Zbar, IsDiagramCentralLie g.pin w Zbar →
      let U := stableToralClass h.pin (L.barredPoint u v)
      U.Nonempty → T.IdentifiesClasses U Zbar

end Langlands.Endoscopy.Weighted
