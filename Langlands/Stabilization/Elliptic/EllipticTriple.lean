import Langlands.Stabilization.Elliptic.DualModel
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # Split elliptic endoscopic triples over a number field

The data here have a section of the endoscopic extension over the Galois group. The
general data of Kottwitz (1984), §§7.1–7.6, are in
`Langlands.Stabilization.Elliptic.GaloisTriple`. -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Endoscopy.Data
open Galois NumberField IsDedekindDomain
open scoped Pointwise

set_option maxHeartbeats 800000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F]
local notation "K" => AlgebraicClosure F
variable {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

/-- Local triviality of the central cocycle. A central translate of the chosen
representative of `s` commutes with the subgroup over the decomposition group. -/
def IsLocallyTrivialAt {W : Type} [Group W] (M : MatrixLGroup W)
    (c : W → ComplexGL M.n) {U : Type} [Group U] (d : U →* W) : Prop :=
  ∃ z : ComplexGL M.n, z ∈ Endoscopy.Data.center M ∧
    ∀ (σ : U) (x : ComplexGL M.n), (x, d σ) ∈ M.group → z * c (d σ) * x = x * z

/-- The split special case of an elliptic datum, with locally trivial global
twisting class. The field `D` is an `EndoscopicDatum` of the untwisted L-group, so
the extension `𝓗` comes with a continuous homomorphic section over the Galois group
(`EndoscopicDatum.split`). Kottwitz (1984), §7.1, does not require such a section:
the general datum is `GaloisEllipticDatum`, and `EllipticDatum.toGalois` maps this
split datum to it. -/
structure EllipticDatum (F : Type) [Field F] [NumberField F]
    (L : MatrixLGroup Gal(AlgebraicClosure F/F)) where
  a : Gal(AlgebraicClosure F/F) → ComplexGL L.n
  D : EndoscopicDatum L.untwisted a
  elliptic : D.IsElliptic
  finite_lift : ∀ v : HeightOneSpectrum (𝓞 F), IsLocallyTrivialAt L D.cocycle
    (decompositionMonoidHom (v.adicCompletion F) ((PlaceEmbeddings.standard F).finite v))
  real_lift : ∀ w : {w : InfinitePlace F // w.IsReal}, IsLocallyTrivialAt L D.cocycle
    (decompositionMonoidHom w.1.Completion ((PlaceEmbeddings.standard F).infinite w.1))

variable [NumberField F]

/-- Kottwitz's isomorphism on the dual side, allowing distinct representatives
of the central cocycle. -/
def EllipticDatum.IsIso (A B : EllipticDatum F L) (x : ComplexGL L.n) : Prop :=
  x ∈ L.dual ∧
  ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.untwisted.n) Gal(AlgebraicClosure F/F) x) • A.D.group = B.D.group ∧
  let s : ComplexGL L.n := A.D.s
  let t : ComplexGL L.n := B.D.s
  ∃ z : ComplexGL L.n, z ∈ Endoscopy.Data.center L ∧ x * s * x⁻¹ = z * t

/-- The split special case of an elliptic triple: a split `EllipticDatum` together
with its quasi-split group and a dual model of that group on the extension `𝓗`
itself. Both the split datum and `DualModel.section_exists` give `𝓗` a section over
the Galois group, which Kottwitz's triples (1984, §7.4) need not have. The general
triple is `GaloisEllipticTriple`, and `EllipticTriple.toGalois` maps this split
triple to it. -/
structure EllipticTriple (F : Type) [Field F] [NumberField F]
    (L : MatrixLGroup Gal(AlgebraicClosure F/F)) extends EllipticDatum F L where
  H : GroupScheme (Spec (CommRingCat.of F))
  quasiSplit : IsQuasiSplit H
  connected : IsConnected ((fun g => (g, (1 : Gal(AlgebraicClosure F/F)))) ⁻¹'
    (D.group : Set (ComplexGL L.untwisted.n × Gal(AlgebraicClosure F/F))))
  model : DualModel F H ⟨L.n, D.group, connected⟩

namespace EllipticTriple

variable (A B : EllipticTriple F L)

/-- The dual isomorphism `x` realizes the inverse of the pullback by `e` on
maximal tori, up to conjugacy in the target dual group. -/
def Realizes (e : A.H ≅ B.H) (x : ComplexGL L.n) : Prop :=
  A.toEllipticDatum.IsIso B.toEllipticDatum x ∧
  ∀ b : Choice F A.H, ∃ (c : Choice F B.H) (f : b.torus ≅ c.torus),
    b.inclusion ≫ e.hom = CommGroupScheme.groupHom f.hom ≫ c.inclusion ∧
    ∃ y : ComplexGL L.n, y ∈ B.D.dual ∧ ∀ z : TorusDualPoints c,
      let u : ComplexGL L.n := A.model.embed b (dualPullback b c
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f.hom) z)
      y * (x * u * x⁻¹) * y⁻¹ = B.model.embed c z

/-- An isomorphism of the two triples over `F`. -/
def IsIso (e : A.H ≅ B.H) : Prop := ∃ x, A.Realizes B e x

/-- Isomorphism of elliptic triples. -/
def Equivalent : Prop := ∃ e, A.IsIso B e

/-- The two rational isomorphisms differ by an inner automorphism over the
algebraic closure, hence by a rational adjoint point. -/
def InnerRelated (e e' : A.H ≅ B.H) : Prop :=
  let BC := GroupScheme.baseChange (algebraBaseMap F K)
  ∃ h : rationalPoints (BC.obj B.H), BC.map e'.hom = BC.map e.hom ≫ ((BC.obj B.H).innerIso h).hom

end EllipticTriple

/-- The comparison of data and triples of Kottwitz (1984), §7.6, restricted to the
split special case: every datum and triple quantified here has a section of `𝓗` over
the Galois group. The elliptic case for Kottwitz's general data is
`GaloisEllipticTripleStatement`. -/
def EllipticTripleStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)}, IsQuasiSplit G →
    Nonempty (DualModel F G L) →
    (∀ D : EllipticDatum F L, Finite D.D.Out ∧ ∃ A : EllipticTriple F L, A.toEllipticDatum = D) ∧
    ∀ A B : EllipticTriple F L,
      (∀ x, A.toEllipticDatum.IsIso B.toEllipticDatum x → ∃ e, A.Realizes B e x) ∧
      ∀ e e' x x', A.Realizes B e x → A.Realizes B e' x' →
        (A.InnerRelated B e e' ↔ x' * x⁻¹ ∈ B.D.outKernel)

end Langlands.Stabilization.Elliptic
