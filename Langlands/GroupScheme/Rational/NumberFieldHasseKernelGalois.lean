import Langlands.GroupScheme.Rational.NumberFieldHasseKernel
import Langlands.Endoscopy.TwistedConjugacy
import Langlands.Galois.RestrictedRamification.PlaceEmbeddings

/-! # Galois classes of everywhere locally trivial torsor classes

`NumberFieldHasseKernel F G` is defined with cocycles on the algebraic-closure cover.
Evaluating such a cocycle at the automorphisms of the algebraic closure gives a Galois
cocycle with values in the geometric points. This module defines that evaluation on
classes and states that it identifies `ker¹(F, G)` with the Galois classes having a
locally constant representative that is a coboundary at every finite and every real place.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Langlands.Endoscopy Langlands.Galois
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme

namespace NumberFieldHasseKernel

variable {F : Type} [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))

/-- Points of `G` over the algebraic closure, with the action of `Gal(F̄/F)` on coefficients. -/
abbrev GeometricPoints := G.affinePoints (CommAlgCat.of F (AlgebraicClosure F))

/-- Points of `G` over an algebraic closure of an extension `L` of `F`. -/
abbrev ClosurePoints (L : Type) [Field L] [Algebra F L] :=
  G.affinePoints (CommAlgCat.of F (AlgebraicClosure L))

/-- `Gal(L̄/L)` acts on the points over `L̄` through its automorphisms over `F`. -/
instance closurePointsAction (L : Type) [Field L] [Algebra F L] :
    MulDistribMulAction Gal(AlgebraicClosure L/L) (ClosurePoints G L) :=
  letI : MulDistribMulAction (AlgebraicClosure L ≃ₐ[F] AlgebraicClosure L) (ClosurePoints G L) :=
    GaloisPoint.coefficientAction F (AlgebraicClosure L) G
  MulDistribMulAction.compHom _ (AlgEquiv.restrictScalarsHom F)

/-- The Galois class of a torsor class: the values of a representing cocycle at the
automorphisms of the algebraic closure. -/
def galoisClass : NumberFieldHasseKernel F G →
    TwistedConjugacy.H1 Gal(AlgebraicClosure F/F) (GeometricPoints G) :=
  Quotient.lift (fun ξ => TwistedConjugacy.schemeClasses
      (Quotient.mk (Cocycle.cohomologySetoid G (GaloisCocycle.cover F (AlgebraicClosure F))) ξ.1))
    (fun a b h => congrArg TwistedConjugacy.schemeClasses
      (Quotient.sound (s := Cocycle.cohomologySetoid G (GaloisCocycle.cover F (AlgebraicClosure F)))
        (a := a.1) (b := b.1) h))

/-- Restriction of `z` along the decomposition map of `j : F̄ → L̄` is a coboundary in the
points over `L̄`. -/
def IsLocallyTrivialAt (L : Type) [Field L] [Algebra F L]
    (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)
    (z : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (GeometricPoints G)) : Prop :=
  ∃ x : ClosurePoints G L, ∀ σ : Gal(AlgebraicClosure L/L),
    Lie.affineMap G j (z.val (decompositionMonoidHom L j σ)) = x * (σ • x)⁻¹

/-- Galois classes with a locally constant representative that is a coboundary at every
finite place and every real place, for the standard place embeddings. -/
def GaloisKernel : Set (TwistedConjugacy.H1 Gal(AlgebraicClosure F/F) (GeometricPoints G)) :=
  {c | ∃ z : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (GeometricPoints G),
    IsLocallyConstant z.val ∧ Quotient.mk _ z = c ∧
    (∀ v : HeightOneSpectrum (𝓞 F),
      IsLocallyTrivialAt G (v.adicCompletion F) ((PlaceEmbeddings.standard F).finite v) z) ∧
    ∀ w : InfinitePlace F, w.IsReal →
      IsLocallyTrivialAt G w.Completion ((PlaceEmbeddings.standard F).infinite w) z}

end NumberFieldHasseKernel

/-- For a smooth affine group over a number field, the Galois class identifies the
everywhere locally trivial torsor classes with the Galois kernel. -/
def NumberFieldHasseKernelGaloisStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [Smooth G.X.hom],
    Function.Injective (NumberFieldHasseKernel.galoisClass G) ∧
      Set.range (NumberFieldHasseKernel.galoisClass G) = NumberFieldHasseKernel.GaloisKernel G

end Langlands.GroupScheme
