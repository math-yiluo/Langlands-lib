import Langlands.Endoscopy.Weighted.DiagramEllipticLevi
import Langlands.Endoscopy.Weighted.DiagramLeviShift
import Langlands.Endoscopy.Weighted.LeviCoverRestriction

/-! # The elliptic Levi and its central shift downstairs -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory GroupScheme LocalDuality
open scoped _root_.CategoryTheory.MonObj

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {m a h b g p n r : DiagramPinned F K} {L : DiagramLieData m a h b g}
  {I : DiagramInnerData L p}

/-- The map of cocharacter lattices induced by the ambient cover. -/
def DiagramShiftData.coverMap (D : DiagramShiftData I n) : p.datum.Y →ₗ[ℤ] n.datum.Y :=
  D.inner.toLinearMap.comp (L.C.e.comp I.inner.symm.toLinearMap)

/-- The pinnings choose corresponding simple systems, with the usual
coroot identification for the ambient cover. -/
def DiagramShiftData.Based (D : DiagramShiftData I n) : Prop :=
  (∀ i, i ∈ p.datum.simple ↔ D.index i ∈ n.datum.simple) ∧
  ∀ i, D.coverMap (p.datum.datum.coroot i) = n.datum.datum.coroot (D.index i)

/-- The Levi in the group downstairs with its restricted covering map,
transported torus and unchanged ambient central term. -/
structure DiagramRestrictedShift (D : DiagramShiftData I n) (E : DiagramEllipticFace I r)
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
  inner : ∀ y, face.push (small.inner y) = w.val.coweightEquiv (D.inner y)
  center : ∀ z, face.push (small.center z).val = (D.center z).val

/-- The standard Levi selected on the cover descends along the actual
cover map, with the same Weyl change in the toral coordinates. -/
def DiagramShiftRestrictionStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {m a h b g p n r : DiagramPinned F K} {L : DiagramLieData m a h b g}
    {I : DiagramInnerData L p} (D : DiagramShiftData I n) (E : DiagramEllipticFace I r),
    D.Based → n.RationalChamber →
    ∃ s : DiagramPinned F K, Nonempty (DiagramRestrictedShift D E s)

end Langlands.Endoscopy.Weighted
