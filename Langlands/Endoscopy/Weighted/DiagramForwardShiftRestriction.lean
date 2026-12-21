import Langlands.Endoscopy.Weighted.DiagramForwardEllipticLevi
import Langlands.Endoscopy.Weighted.DiagramShiftRestriction

/-! # The central shift for the forward Weyl action -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory GroupScheme LocalDuality
open scoped _root_.CategoryTheory.MonObj

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {m a h b g p n r : DiagramPinned F K} {L : DiagramLieData m a h b g}
  {I : DiagramInnerData L p}

/-- The Levi in the group downstairs with its restricted covering map,
transported torus and unchanged ambient central term. -/
structure DiagramForwardRestrictedShift (D : DiagramShiftData I n) (E : DiagramForwardEllipticFace I r)
    (s : DiagramPinned F K) where
  face : DiagramStandardFace n s (D.coverMap E.ν)
  cochar : CommGroupScheme.groupHom E.face.cochar ≫ p.pin.inclusion ≫ D.f =
    CommGroupScheme.groupHom face.cochar ≫ n.pin.inclusion
  small : DiagramShiftData E.small s
  square : E.face.incl ≫ D.f = small.f ≫ face.incl
  preimage : SubgroupFunctor.range E.face.incl =
    (SubgroupFunctor.range face.incl).comap D.f
  roots : ∀ i, face.index (small.index i) = D.index (E.face.index i)
  w : n.datum.datum.weylGroup
  perm : ∀ i, w.val.indexEquiv (D.index i) = D.index (E.w.val.indexEquiv i)
  inner : ∀ y, face.push (small.inner y) = w.val.coweightEquiv.symm (D.inner y)
  center : ∀ z, face.push (small.center z).val = (D.center z).val

/-- The standard Levi selected on the cover descends along the actual
cover map, with the same Weyl change in the toral coordinates. -/
def DiagramForwardShiftRestrictionStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {m a h b g p n r : DiagramPinned F K} {L : DiagramLieData m a h b g}
    {I : DiagramInnerData L p} (D : DiagramShiftData I n) (E : DiagramForwardEllipticFace I r),
    D.Based → n.RationalChamber →
    ∃ s : DiagramPinned F K, Nonempty (DiagramForwardRestrictedShift D E s)

end Langlands.Endoscopy.Weighted
