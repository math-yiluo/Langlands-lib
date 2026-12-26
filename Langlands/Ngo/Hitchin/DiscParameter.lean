import Langlands.Ngo.Hitchin.BoundaryDisc
import Langlands.Ngo.Hitchin.InducedModification

/-! # Modifications from a point on a finite cover of a formal disc -/

noncomputable section
universe u w t
open CategoryTheory AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor
open Scheme.IdealSheafData
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace NeutralKernel.Support.Disc

variable {k : Type u} [Field k] {X Z : Over (Spec (.of k))}
  {K : CommGroupScheme X.left} {D : Support (X := X) K} {v : D.bad} (d : D.Disc v)
  {J : CommGroupScheme X.left} (p : Z ⟶ X) (E : UnitRestriction p.left J)

/-- The transition on the punctured disc comes from an equation cutting
out just the chosen reduced point of the cover. -/
def IsParameter (y : Z.left) (hy : IsClosed {y}) (x : d.loops J) : Prop :=
  ∃ t : Γ(((Over.pullback p.left).obj (Over.mk d.p)).left, ⊤),
    (vanishingIdeal (X := Z.left) ⟨{y}, hy⟩).comap ((Over.pullback p.left).obj (Over.mk d.p)).hom =
      .ofIdealTop (Ideal.span {t}) ∧
    (E.points d.overlap (d.loopPoint J x) : Γ(((Over.pullback p.left).obj d.overlap).left, ⊤)) =
      ((Over.pullback p.left).map d.toDisc).left.appTop t

/-- Change the group of a loop independently of the group specifying the support. -/
abbrev changeGroup {H : CommGroupScheme X.left} (j : J ⟶ H) : d.loops J →* d.loops H :=
  targetLoop ((GroupScheme.baseChange d.p).map (CommGroupScheme.groupHom j))

end NeutralKernel.Support.Disc

/-- Local equation and component formula for a cocharacter evaluated on one
point parameter, allowing a change of group and an integral correction. -/
def DiscParameterStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (X Z : Over (Spec (.of k)))
    [IsIntegral X.left] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    [GeometricallyConnected X.hom] [IsIntegral Z.left] [IsProper Z.hom]
    [SmoothOfRelativeDimension 1 Z.hom] (p : Z ⟶ X) [IsFinite p.left] [Flat p.left]
    [LocallyOfFinitePresentation p.left] {K : CommGroupScheme X.left}
    (D : NeutralKernel.Support (X := X) K) (v : D.bad) (d : D.Disc v)
    (y : Z.left) (hy : IsClosed {y}), p.left y = v.val →
  ∀ (J : CommGroupScheme X.left) [IsAffineHom J.X.hom] [Smooth J.X.hom]
    (E : UnitRestriction p.left J),
    (∃ u : d.loops J, d.IsParameter p E y hy u) ∧
    ∀ u : d.loops J, d.IsParameter p E y hy u →
    ∀ {I : Type w} [Fintype I] {N : Type t} [AddCommGroup N]
      {B G H : CommGroupScheme X.left} [IsAffineHom B.X.hom] [Smooth B.X.hom]
      [IsAffineHom G.X.hom] [Smooth G.X.hom] [IsAffineHom H.X.hom] [Smooth H.X.hom]
      (U : PowerCoordinates J B I) (b : Module.Basis I ℤ N) (j : G ⟶ H) (q : B ⟶ H)
      (x : d.loops G) (P : FppfTorsor G.toGrp),
      IsModification d.toComplement d.toDisc (d.loopPoint G x) P →
      ∀ (n : N) (a : rationalPoints (d.model H)),
        d.changeGroup j x = d.changeGroup (U.column b n ≫ q) u *
          sectionLoop (d.model H) a →
        picardComponentsMap X j (picardClass X G P) =
          picardComponentsMap X q ((U.latticeDegree (E.modificationDegree p) b).symm n)

end Langlands.Ngo.Hitchin
