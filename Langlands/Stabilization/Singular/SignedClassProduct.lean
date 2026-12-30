import Langlands.Stabilization.Singular.AdelicSumProduct
import Langlands.Stabilization.Singular.SemisimpleSignSupport

/-! # Product formula for the signed class sum -/

noncomputable section
namespace Langlands.Stabilization.Singular

open _root_.CategoryTheory _root_.AlgebraicGeometry Global Elliptic Function GroupScheme
open GroupScheme.GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

/-- Evaluate the sign on the section corresponding to a point over a completion. -/
def placePointSign {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) : (v : Place F) → PlaceGroupPoints F G v → ℤˣ
  | .inl w, x => centralizerSign (connectedReductiveFieldExtensionStatement F
      (InfiniteCompletion F w) G hG) ((baseChangeCoeffEquiv F (InfiniteCompletion F w) G).symm x)
  | .inr v, x => centralizerSign (connectedReductiveFieldExtensionStatement F
      (FiniteCompletion F v) G hG) ((baseChangeCoeffEquiv F (FiniteCompletion F v) G).symm x)

/-- Local class sign with the choice of a representative eliminated on the adelic locus below. -/
def placeClassSign {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (v : Place F) (c : ConjClasses (PlaceGroupPoints F G v)) : ℤˣ :=
  placePointSign hG v (Classical.choose c.exists_rep)

/-- With product normalization of the weights, the class sum of signed products
is the product of the local signed sums. The local orbital coefficients are
extended by zero away from the matching classes. -/
def SignedClassProductStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (r : SemisimpleDatum F G),
    (∀ b : AdelicClasses F G r.geometricClass,
      (∀ (v : Place F) (y : PlaceGroupPoints F G v), ConjClasses.mk y = classAt b v →
        placePointSign r.hG v y = placeClassSign r.hG v (classAt b v)) ∧
      (mulSupport fun v => placeClassSign r.hG v (classAt b v)).Finite ∧
      (∏ᶠ v, placeClassSign r.hG v (classAt b v)) = r.classSign b) ∧
    ∀ (a : AdelicClasses F G r.geometricClass) (S : Finset (Place F))
      (Δ O : ∀ v : Place F, ConjClasses (PlaceGroupPoints F G v) → ℂ)
      (ω : AdelicClasses F G r.geometricClass → r.parameters →* ℂˣ) (κ : r.parameters),
      (∀ b : AdelicClasses F G r.geometricClass,
        (mulSupport fun v => Δ v (classAt b v)).Finite ∧
        (∏ᶠ v, Δ v (classAt b v)) = (ω b κ : ℂ)) →
      (∀ v, (support (O v)).Finite) → (∀ v c, O v c ≠ 0 → MatchesAt r v c) →
      (∀ v ∉ S, O v (classAt a v) = 1 ∧ ∀ c, c ≠ classAt a v → O v c = 0) →
      let P := fun b : AdelicClasses F G r.geometricClass => ∏ᶠ v, O v (classAt b v)
      let U := fun v => ∑ᶠ c, Δ v c * ((placeClassSign r.hG v c : ℤ) : ℂ) * O v c
      (support P).Finite ∧ (mulSupport U).Finite ∧
      r.kappaOrbitalSum ω P κ = ∏ᶠ v, U v ∧
      HasSum (fun b => (ω b κ : ℂ) * ((r.classSign b : ℤ) : ℂ) * P b) (∏ᶠ v, U v) ∧
      HasProd U (r.kappaOrbitalSum ω P κ)

end Langlands.Stabilization.Singular
