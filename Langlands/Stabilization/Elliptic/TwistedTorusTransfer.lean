import Langlands.Stabilization.Elliptic.RationalTransferSteps
import Langlands.Stabilization.Elliptic.AdmissibleImageGaloisStable

/-! # Rational conjugates of embeddings of tori with Galois-stable conjugacy class

Kottwitz (1982), Corollary 2.2, in the form used for the rational transfer of strongly
regular elliptic classes, and a reduction of `RationalTransferExistenceStatement` that uses
it in place of `AdmissibleImageGaloisStableStatement` and
`StronglyRegularStableClassRationalStatement`. -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Kottwitz (1982), Corollary 2.2, on rational points, for quasi-split groups with simply
connected derived groups: let `T` be a torus over `F` and `f` an isomorphism over the
algebraic closure from `T` to a rational maximal torus `T_a` of `G`, such that for every
Galois automorphism `σ` the composite `f⁻¹ ∘ σ(f)` is the restriction of conjugation by a
point of `G`. Then one point `g` of `G` over the algebraic closure conjugates the image
`i_a(f(t))` of every rational point `t` of `T` to a rational point of `G`. -/
def TwistedTorusTransferStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))},
    IsQuasiSplit G → (∀ a : Choice F G, IsSimplyConnected a.derived) →
    ∀ (a : Choice F G) (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
    ∀ (f : (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj T ≅
        (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj a.torus),
      (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        ∃ g, a.IsConjugationComparison (AlgebraicClosure F) a g
          (f.symm ≪≫ GaloisConj.iso σ f)) →
      ∃ g : rationalPoints
          ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj G),
        ∀ t : rationalPoints T.toGrp, ∃ γ₀ : SectionPoints F G,
          g * rationalPoints.map
              ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map a.inclusion)
              (rationalPoints.map (CommGroupScheme.groupHom f.hom)
                (baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) T.toGrp t)) *
              g⁻¹ =
            baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) G γ₀

/-- `TwistedTorusTransferStatement` and the last three steps of
`RationalTransferExistenceReductionStatement` give `RationalTransferExistenceStatement`. -/
def RationalTransferExistenceTwistedReductionStatement : Prop :=
  TwistedTorusTransferStatement → RationalCentralizerTorusStatement →
    AdmissibleDescentStatement → AdmissibleEllipticStatement →
    RationalTransferExistenceStatement

end Langlands.Stabilization.Elliptic
