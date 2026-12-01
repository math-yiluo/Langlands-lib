import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.GaloisTransportEmbedding
import Langlands.Correspondence.Laumon.FinitePushforwardConductorReduction
import Langlands.WeilDeligne.InductionAlong
import WeilConjectures.AlgebraicGeometry.NormalizationCover

/-!
# Swan conductors of an induced representation at a closed point of a curve

Let `f : Y → X` be a finite morphism of smooth integral curves over a finite field with
separable extension of function fields `K(Y) / K(X)`, and fix an isomorphism
`τ : K(Y)^sep ≃ K(X)^sep` of separable closures over `K(X)`, so that `Gal(K(Y)^sep/K(Y))` is the
open subgroup `Gal(K(X)^sep/τ K(Y))` of `Gal(K(X)^sep/K(X))` (`galoisTransportHom`). Let `A` be
a continuous `ℓ`-adic representation of `Gal(K(Y)^sep/K(Y))` with a finite model, `ℓ` prime to
the characteristic, and `x` a closed point of `X`.

`InducedCompletionSwanStatement` computes the Swan conductor at `x` of the induced
representation `Ind A`, computed through a completion datum at a place above `x` as in
`completionSwan`, in terms of the Swan conductors of `A` at the points `y` above `x`:

`deg x · sw_x(Ind A) = Σ_{y ↦ x} deg y · (sw_y(A) + (δ_y + 1 − e_y) dim A)`.

The restriction of `Ind A` to the decomposition group of a place above `x` is the sum, over the
points `y` above `x`, of the representations induced from the decomposition groups of places
above `y` (Mackey; Serre, *Local Fields*, II §3 for the places of `K(Y)` above `x`). The
completions identify these decomposition groups with the absolute Galois groups of
`F = κ(x)((t))` and of the completion `E_y` of `K(Y)` at `y`, with `e(E_y/F) = e_y`,
`f(E_y/F) deg x = deg y` and different exponent `δ_y` (Serre, *Local Fields*, III §4,
Proposition 10, printed p. 52). The induction formula for the Artin conductor (Serre,
*Local Fields*, VI §2, Proposition 4 and its corollary, printed pp. 101–102), with the tame
parts subtracted, gives the summand of `y`,
`f(E_y/F) (sw_y(A) + (δ_y + 1 − e_y) dim A)` (Raynaud 1965, §4, proof of Lemme 1, p. 134).
-/

noncomputable section

universe u v

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale
open Langlands.Henniart.LocalNumerical (IsLadicContinuous IsLadicDefinedOverFiniteExtension)

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

set_option synthInstance.maxHeartbeats 400000 in
/-- **Swan conductors of an induced representation at a closed point.** For a finite morphism
`f : Y → X` of smooth integral curves over a finite field with separable extension of function
fields, an isomorphism `τ : K(Y)^sep ≃ K(X)^sep` restricting to the identity of `K(X)`, a
continuous `ℓ`-adic representation `A` of `Gal(K(Y)^sep/K(Y))` with a finite model, a closed
point `x` of `X` and completion choices `cx` at `x` and `cy y` at the closed points `y` of `Y`:
`deg x · sw_x(Ind A) = Σ_{y ↦ x} deg y · (sw_y(A) + (δ_y + 1 − e_y) dim A)`. Here `Ind A` is
induced along `σ ↦ τ σ τ⁻¹`, `sw_x` is `ladicSwan` of the restriction to the decomposition group
of the place of `cx` along the isomorphism `φ⁻¹` of its completion datum, and similarly for
`sw_y`; `δ_y` is `curveDifferentExponent f y` and `e_y` the ramification index. -/
def InducedCompletionSwanStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X Y : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    [QuasiCompact X.hom] [IsIntegral X.left]
    [SmoothOfRelativeDimension 1 Y.hom] [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    [QuasiCompact Y.hom] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] (hgen : f.left (genericPoint Y.left) = genericPoint X.left)
    (_ : letI := (f.left.functionFieldMap hgen).hom.toAlgebra
      Algebra.IsSeparable X.left.functionField Y.left.functionField),
    haveI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
    letI := (f.left.functionFieldMap hgen).hom.toAlgebra
    haveI : FiniteDimensional X.left.functionField Y.left.functionField :=
      f.left.finiteDimensional_functionField hgen
    ∀ (τ : SeparableClosure Y.left.functionField ≃+* SeparableClosure X.left.functionField)
      (hτ : ∀ a : X.left.functionField,
        τ (algebraMap Y.left.functionField (SeparableClosure Y.left.functionField)
            (algebraMap X.left.functionField Y.left.functionField a)) =
          algebraMap X.left.functionField (SeparableClosure X.left.functionField) a)
      (A : FiniteRepresentation.{0, u, v} (PadicAlgCl ℓ)
        Gal(SeparableClosure Y.left.functionField/Y.left.functionField)),
      IsLadicContinuous ℓ A → IsLadicDefinedOverFiniteExtension ℓ A →
      ∀ (x : X.left.finitePoints) (cx : PointCompletionChoice X.left x.1)
        (cy : ∀ y : Y.left.finitePoints, PointCompletionChoice Y.left y.1),
        (X.hom.degreeOver x.1 : ℝ) *
            ladicSwan cx.datum.φ.symm.toMulEquiv.toMonoidHom
              (FiniteRepresentation.restrict
                (AlgEquiv.restrictScalarsHom X.left.functionField :
                  Gal(SeparableClosure X.left.functionField/
                      placeDecompositionField X.left cx.W cx.Q) →*
                    Gal(SeparableClosure X.left.functionField/X.left.functionField))
                (FiniteRepresentation.induceAlong (galoisTransportHom τ hτ)
                  (galoisTransportHom_injective τ hτ) A)) =
          ∑ᶠ (y : Y.left.finitePoints) (_ : f.left y.1 = x.1), (Y.hom.degreeOver y.1 : ℝ) *
            (ladicSwan (cy y).datum.φ.symm.toMulEquiv.toMonoidHom
                (FiniteRepresentation.restrict
                  (AlgEquiv.restrictScalarsHom Y.left.functionField :
                    Gal(SeparableClosure Y.left.functionField/
                        placeDecompositionField Y.left (cy y).W (cy y).Q) →*
                      Gal(SeparableClosure Y.left.functionField/Y.left.functionField)) A) +
              ((curveDifferentExponent f.left y.1 : ℤ) + 1 - f.left.ramificationIndex y.1 : ℤ) *
                (Module.finrank (PadicAlgCl ℓ) A : ℤ))

end Langlands.Henniart.Laumon
