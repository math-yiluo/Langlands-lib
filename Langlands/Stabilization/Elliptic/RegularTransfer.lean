import Langlands.Stabilization.Elliptic.EllipticTriple
import Langlands.Stabilization.Elliptic.AdelicFibre
import Langlands.GroupScheme.IntegralModel

/-! # Transfer of strongly regular elliptic classes and the image of s -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
variable {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
local notation "K" => AlgebraicClosure F

/-- A rational representative with its full centralizer, an elliptic maximal torus. -/
structure StrongRepresentative (F : Type) [Field F] (G : GroupScheme (Spec (CommRingCat.of F))) where
  a : Choice F G
  t : rationalPoints a.torus.toGrp
  elliptic : IsEllipticTorus a
  centralizer : (G.pointCentralizer (rationalPoints.map a.inclusion t)).IsRepresentedBy a.inclusion

/-- The element of the ambient group. -/
def StrongRepresentative.element (r : StrongRepresentative F G) : SectionPoints F G :=
  rationalPoints.map r.a.inclusion r.t

/-- Geometric conjugacy class of the rational section. -/
def StrongRepresentative.stable (r : StrongRepresentative F G) : GeometricClass F G :=
  ConjClasses.mk (extendSection F G K r.element)

/-- Strongly regular elliptic stable classes with a rational point. -/
def StrongClass (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F))) :=
  ↥(Set.range (StrongRepresentative.stable (F := F) (G := G)))

/-- The underlying geometric conjugacy class. -/
def StrongClass.geometric (z : StrongClass F G) : GeometricClass F G := z.val

/-- A single representative to fix coordinates on the Kottwitz group. -/
def StrongClass.rep (z : StrongClass F G) : StrongRepresentative F G := z.property.choose

/-- The stable class paired with an element of its Kottwitz group. -/
abbrev RegularPair (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F))) :=
  Σ z : StrongClass F G, kottwitzGroup z.rep.a

variable (M : DualModel F G L) (A : EllipticTriple F L)

/-- An isomorphism from an endoscopic torus to an ambient torus belongs to
the canonical geometric class when its dual respects the two embeddings. -/
def AdmissibleVia (b : Choice F A.H) (a : Choice F G)
    (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus) (x : ComplexGL L.n) : Prop :=
  x ∈ L.dual ∧ ∀ z : TorusDualPoints a,
    let u : ComplexGL L.n := A.model.embed b (dualPullback b a f.hom z)
    x * u * x⁻¹ = M.embed a z

/-- Test strong regularity of the image over the algebraic closure. This test
does not require a rational transfer or an element of the Kottwitz group. -/
def HasStrongImage (r : StrongRepresentative F A.H) : Prop :=
  let BC := GroupScheme.baseChange (algebraBaseMap F K)
  let TC := CommGroupScheme.baseChange (algebraBaseMap F K)
  ∃ (a : Choice F G) (f : TC.obj r.a.torus ≅ TC.obj a.torus) (x : ComplexGL L.n),
    AdmissibleVia M A r.a a f x ∧
    let t := baseChangeSectionHom (algebraBaseMap F K) r.a.torus.toGrp r.t
    let i := BC.map a.inclusion
    let y := rationalPoints.map i (rationalPoints.map (CommGroupScheme.groupHom f.hom) t)
    ((BC.obj G).pointCentralizer y).IsRepresentedBy i

/-- Endoscopic stable classes in the strongly regular part of the ambient group. -/
abbrev EndoscopicClasses := {z : StrongClass F A.H // HasStrongImage M A z.rep}

/-- The correspondence of §6.10(b), with a rational torus isomorphism taking
one section to the other and carrying `s` to the specified class modulo the centre. -/
def ComesFrom (z : EndoscopicClasses M A) (p : RegularPair F G) : Prop :=
  let b := z.val.rep
  let a := p.1.rep
  ∃ (f : b.a.torus ≅ a.a.torus) (x : ComplexGL L.n) (u : TorusDualPoints a.a),
    rationalPoints.map (CommGroupScheme.groupHom f.hom) b.t = a.t ∧
    AdmissibleVia M A b.a a.a ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso f) x ∧
    (let s : ComplexGL L.n := A.D.s
     x * s * x⁻¹ = M.embed a.a u) ∧ toScDual a.a u = p.2.val.val

/-- Rational transfer and well-definedness of the class and the element κ. -/
def RegularTransferStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F G L),
    IsQuasiSplit G → (∀ a : Choice F G, IsSimplyConnected a.derived) →
    ∀ (A : EllipticTriple F L) (z : EndoscopicClasses M A), ∃! p, ComesFrom M A z p

end Langlands.Stabilization.Elliptic
