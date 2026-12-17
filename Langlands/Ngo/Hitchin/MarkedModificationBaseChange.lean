import Langlands.Ngo.Hitchin.PointedModificationSquare

/-!
# Base change of the square at the mark

The square, local equation and overlap unit used in the modification of
Ngô, Proposition 5.5.1, can all be pulled back to an arbitrary test.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace Langlands.Ngo.Hitchin

variable {Z S Z' S' : Scheme.{u}} {z : Z ⟶ S} {z' : Z' ⟶ S'}

/-- The properties needed to use the literal pullbacks of the pieces and
arrows as a modification square. -/
structure ModificationSquare.PullbackConditions (Q : ModificationSquare S) (f : S' ⟶ S) : Prop where
  openPiece : IsOpenImmersion ((Over.pullback f).obj Q.U).hom
  etalePiece : Etale ((Over.pullback f).obj Q.D).hom
  overlap : IsPullback ((Over.pullback f).map Q.i).left ((Over.pullback f).map Q.j).left
    ((Over.pullback f).obj Q.U).hom ((Over.pullback f).obj Q.D).hom
  excision : letI := openPiece
             IsIso (Limits.pullback.snd ((Over.pullback f).obj Q.D).hom
               (Scheme.IdealSheafData.vanishingIdeal
                 ((Over.pullback f).obj Q.U).hom.opensRange.compl).subschemeι)

/-- Keep the exact pieces and arrows used in `IsTestModification`. -/
def ModificationSquare.baseChange (Q : ModificationSquare S) (f : S' ⟶ S)
    (h : Q.PullbackConditions f) : ModificationSquare S' where
  U := (Over.pullback f).obj Q.U
  D := (Over.pullback f).obj Q.D
  K := (Over.pullback f).obj Q.K
  i := (Over.pullback f).map Q.i
  j := (Over.pullback f).map Q.j
  openPiece := h.openPiece
  etalePiece := h.etalePiece
  overlap := h.overlap
  excision := h.excision

/-- The lift, parameter and unit agree with those on the original square. -/
def IsMarkedModificationPullback {Q : ModificationSquare S} (M : MarkedModification z Q)
    (b : Z' ⟶ Z) (f : S' ⟶ S) (h : Q.PullbackConditions f)
    (N : MarkedModification z' (Q.baseChange f h)) : Prop :=
  N.d ≫ Limits.pullback.fst Q.D.hom f = b ≫ M.d ∧
  N.t = (Limits.pullback.fst Q.D.hom f).appTop M.t ∧
  N.u = Units.map ((Limits.pullback.fst Q.K.hom f).appTop.hom.toMonoidHom) M.u

/-- Pullback along a cartesian change of the marked scheme preserves the
marked modification, even for nonflat base change. -/
def MarkedModificationBaseChangeStatement : Prop :=
  ∀ {Z S Z' S' : Scheme.{u}} {z : Z ⟶ S} [IsClosedImmersion z] {z' : Z' ⟶ S'}
    {b : Z' ⟶ Z} {f : S' ⟶ S}, IsPullback b z' z f →
    ∀ (Q : ModificationSquare S) (M : MarkedModification z Q),
    ∃ (h : Q.PullbackConditions f) (N : MarkedModification z' (Q.baseChange f h)),
      IsMarkedModificationPullback M b f h N

end Langlands.Ngo.Hitchin
