import Langlands.Ngo.Local.ScalarTransferComparison
import Langlands.Ngo.Local.AffineTransferChart
import Langlands.Ngo.Local.TwistedDisc

/-! # Splitting the twisted disc transfer in a common frame -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
universe u v w z t

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Cameral.HasTransfer
open FixedChart AffineChart Local

variable {k : Type u} [Field k] {I : Type v} [Finite I] {J : Type w} [Finite J]
  {X : Type u} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
  {G : RootDatum I X Y} {H : RootDatum J X Y} {h : IsRootSubdatum G H}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D E C : Type t} [Group D] [Group E] [Group C]
  {ρ : EtaleRightTorsor S D} {σ : EtaleRightTorsor S E} {Q : EtaleRightTorsor S C}
  {a : D →* G.Aut} {b : E →* H.Aut} {θ : C →* D} {φ : C →* E}
  {A : ToralTwist f ρ a} {B : ToralTwist f σ b}
  {δ : Q.ChangeOfGroup ρ θ} {η : Q.ChangeOfGroup σ φ}
  {ν : B.base.bundle ⟶ A.base.bundle} {l : IsFramedTransfer h A B δ η ν}
  {M : GroupScheme A.base.bundle.left} {N : GroupScheme B.base.bundle.left}
  {e : Evaluation A M} {e' : Evaluation B N}
  {L : Type u} [Field L] [Algebra k L] {r : Spec (CommRingCat.of (PowerSeries L)) ⟶ S}
  (s : Q.F.obj (op (Over.mk r))) (c : Over.mk r ⟶ B.base.bundle)
  (w : HasTransfer l e e') (he : e.IsRoot) (he' : e'.IsRoot)
  (d : toralInvariants k H →ₐ[k] PowerSeries L)
  (hd : param (η.map.app _ s) c = Spec.map (CommRingCat.ofHom d.toRingHom))

include w he he' hd in
theorem framedSquare : PointSquare (w.atParameter c.left)
    (pointIso δ s (c ≫ ν) (ambientParam h d.toRingHom) (ambient_spec s c d.toRingHom hd l) he)
    (pointIso η s c d.toRingHom hd he')
    (Functor.whiskerLeft (parameterTest d.toRingHom) (transferRoot k h)) := by
  intro T x
  exact pointIso_transfer s c T w he he' d.toRingHom hd x

variable [IsAffineHom M.X.hom] [IsAffineHom N.X.hom]
  [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
  [G.IsReduced] [H.IsReduced] {bG : G.Base} {bH : H.Base}
  (hg : GoodCharacteristic k bG) (hh : GoodCharacteristic k bH)
  {P : CommGroupScheme (Spec (CommRingCat.of (toralInvariants L G)))}
  {R : CommGroupScheme (Spec (CommRingCat.of (toralInvariants L H)))}
  [IsAffine P.toGrp.X.left] [IsAffine R.toGrp.X.left]
  (i : affinePointFunctor P.toGrp ≅ rootFunctor L G)
  (j : affinePointFunctor R.toGrp ≅ rootFunctor L H)
  {K : Type u} [Field K] [Algebra K L] (x : Spec (CommRingCat.of (PowerSeries K)) ⟶ B.base.bundle.left)
  (hx : Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap K L))) ≫ x = c.left)

/-- Identify a twisted transfer after extension to a disc admitting a common frame. -/
def splitDiscExtension : DiscMapExtension (w.atParameter x)
    (endoscopicTransfer h (extendArc d) i j) := by
  have hu : DiscMapExtension (w.atParameter x) (w.atParameter c.left) := by
    rw [← hx]
    exact w.discExtension x L
  have : IsAffine (Over.mk r).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of (PowerSeries L))))
  have ha := affineSpecialization (c.left ≫ ν.left) M
  have hb := affineSpecialization c.left N
  exact splitExtension h d i j hg hh (framedSquare s c w he he' d hd) hu

end Langlands.Ngo.Cameral.HasTransfer
