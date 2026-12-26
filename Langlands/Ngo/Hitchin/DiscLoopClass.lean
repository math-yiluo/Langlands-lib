import Langlands.Ngo.Hitchin.BoundaryDisc
import Langlands.Ngo.Hitchin.PicardExtension

/-! # Picard component classes of single-disc modifications -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Multiplicative
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false

namespace NeutralKernel.Support.Disc

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}
  {K : CommGroupScheme X.left} {D : Support (X := X) K} {v : D.bad}

/-- The homomorphisms determined by modifications at a fixed formal disc,
for all smooth affine commutative group schemes on the curve. -/
structure LoopClassMap [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]
    (d : D.Disc v) where
  value : ∀ (J : CommGroupScheme X.left) [Smooth J.X.hom] [IsAffineHom J.X.hom],
    d.loops J →* Multiplicative (picardComponents X J)
  exists_modification : ∀ (J : CommGroupScheme X.left) [Smooth J.X.hom] [IsAffineHom J.X.hom]
    (x : d.loops J), ∃ P : FppfTorsor J.toGrp,
      IsModification d.toComplement d.toDisc (d.loopPoint J x) P
  computes : ∀ (J : CommGroupScheme X.left) [Smooth J.X.hom] [IsAffineHom J.X.hom]
    (x : d.loops J) (P : FppfTorsor J.toGrp),
    IsModification d.toComplement d.toDisc (d.loopPoint J x) P →
      (value J x).toAdd = picardClass X J P
  integral : ∀ (J : CommGroupScheme X.left) [Smooth J.X.hom] [IsAffineHom J.X.hom]
    (a : rationalPoints (d.model J)), value J (sectionLoop (d.model J) a) = 1
  natural : ∀ {J H : CommGroupScheme X.left} [Smooth J.X.hom] [IsAffineHom J.X.hom]
    [Smooth H.X.hom] [IsAffineHom H.X.hom] (i : J ⟶ H) (x : d.loops J),
    (value H (targetLoop ((GroupScheme.baseChange d.p).map (CommGroupScheme.groupHom i)) x)).toAdd =
      picardComponentsMap X i (value J x).toAdd

end NeutralKernel.Support.Disc

/-- The global class of a geometric loop is well defined, additive in the
transition and compatible with extension of the structure group. -/
def DiscLoopClassStatement : Prop :=
  ∀ {k : Type u} [Field k] (X : Over (Spec (.of k))) [IsSeparated X.hom]
    [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]
    {K : CommGroupScheme X.left} (D : NeutralKernel.Support (X := X) K)
    (v : D.bad) (d : D.Disc v), Nonempty d.LoopClassMap

end Langlands.Ngo.Hitchin
