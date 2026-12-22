import Langlands.Stabilization.Elliptic.RationalTransfer

/-! # Steps of the rational transfer of strongly regular elliptic classes

The existence half of Kottwitz (1986), §6.10(b), split into five statements and the
reduction of `RationalTransferExistenceStatement` to them. -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The geometric conjugacy class of a point over the algebraic closure is stable under
the Galois group: every Galois conjugate of the point is conjugate to it. -/
def IsGaloisStableClass {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (w : G.affinePoints (CommAlgCat.of F (AlgebraicClosure F))) : Prop :=
  ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
    IsConj (G.affinePointMap
      (CommAlgCat.ofHom (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)) w) w

/-- The image in the ambient group of a rational point of an endoscopic torus under an
admissible isomorphism over the algebraic closure has a Galois-stable geometric class. -/
def AdmissibleImageGaloisStableStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F G L) (A : EllipticTriple F L)
    (b : Choice F A.H) (t : rationalPoints b.torus.toGrp) (a : Choice F G)
    (f : (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj a.torus)
    (x : ComplexGL L.n), AdmissibleVia M A b a f x →
    IsGaloisStableClass (baseChangeBasePointsEquiv (algebraBaseMap F (AlgebraicClosure F)) G
      (rationalPoints.map
        ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map a.inclusion)
        (rationalPoints.map (CommGroupScheme.groupHom f.hom)
          (baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) b.torus.toGrp t))))

/-- Kottwitz (1982), Theorem 4.1, for strongly regular elements: in a quasi-split group
with simply connected derived group, a Galois-stable geometric class of a point whose
centralizer is a maximal torus contains a rational point. -/
def StronglyRegularStableClassRationalStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))},
    IsQuasiSplit G → (∀ a : Choice F G, IsSimplyConnected a.derived) →
    ∀ (a : Choice F G)
      (y : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj G)),
      (((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj G).pointCentralizer
          y).IsRepresentedBy
        ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map a.inclusion) →
      IsGaloisStableClass (baseChangeBasePointsEquiv (algebraBaseMap F (AlgebraicClosure F)) G y) →
      ∃ (γ₀ : SectionPoints F G)
        (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj G)),
        g * y * g⁻¹ = baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) G γ₀

/-- A rational point conjugate over the algebraic closure to a point of a maximal torus
with that torus as centralizer has a maximal rational torus as centralizer; the conjugation
restricts to an isomorphism of the two tori taking one point to the other. -/
def RationalCentralizerTorusStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))},
    IsConnectedReductive G → ∀ (a : Choice F G)
    (τ : rationalPoints
      ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj a.torus.toGrp)),
    (((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj G).pointCentralizer
        (rationalPoints.map
          ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map a.inclusion)
          τ)).IsRepresentedBy
      ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map a.inclusion) →
    ∀ (γ₀ : SectionPoints F G)
      (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj G)),
      g * rationalPoints.map
          ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map a.inclusion) τ *
          g⁻¹ =
        baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) G γ₀ →
      ∃ (a' : Choice F G) (t' : rationalPoints a'.torus.toGrp),
        rationalPoints.map a'.inclusion t' = γ₀ ∧
        (G.pointCentralizer γ₀).IsRepresentedBy a'.inclusion ∧
        ∃ e : (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj a.torus ≅
            (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj a'.torus,
          a.IsConjugationComparison (AlgebraicClosure F) a' g e ∧
          rationalPoints.map (CommGroupScheme.groupHom e.hom) τ =
            baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) a'.torus.toGrp t'

/-- An admissible isomorphism over the algebraic closure from an endoscopic torus to a
rational maximal torus, taking a rational point to a rational point with that torus as
centralizer, is the base change of an isomorphism over `F`. -/
def AdmissibleDescentStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F G L) (A : EllipticTriple F L)
    (b : Choice F A.H) (t : rationalPoints b.torus.toGrp) (a : Choice F G)
    (t' : rationalPoints a.torus.toGrp),
    (G.pointCentralizer (rationalPoints.map a.inclusion t')).IsRepresentedBy a.inclusion →
    ∀ (f : (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj b.torus ≅
        (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj a.torus)
      (x : ComplexGL L.n), AdmissibleVia M A b a f x →
      rationalPoints.map (CommGroupScheme.groupHom f.hom)
          (baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) b.torus.toGrp t) =
        baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) a.torus.toGrp t' →
      ∃ f₀ : b.torus ≅ a.torus,
        (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).mapIso f₀ = f ∧
        rationalPoints.map (CommGroupScheme.groupHom f₀.hom) t = t'

/-- A rational maximal torus of the ambient group admitting a rational admissible
isomorphism from an elliptic maximal torus of the endoscopic group is elliptic. -/
def AdmissibleEllipticStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F G L),
    IsQuasiSplit G → (∀ a : Choice F G, IsSimplyConnected a.derived) →
    ∀ (A : EllipticTriple F L) (b : Choice F A.H) (a : Choice F G) (f : b.torus ≅ a.torus)
      (x : ComplexGL L.n),
      AdmissibleVia M A b a
        ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).mapIso f) x →
      IsEllipticTorus b → IsEllipticTorus a

/-- The five statements above give `RationalTransferExistenceStatement`. -/
def RationalTransferExistenceReductionStatement : Prop :=
  AdmissibleImageGaloisStableStatement → StronglyRegularStableClassRationalStatement →
    RationalCentralizerTorusStatement → AdmissibleDescentStatement →
    AdmissibleEllipticStatement → RationalTransferExistenceStatement

end Langlands.Stabilization.Elliptic
