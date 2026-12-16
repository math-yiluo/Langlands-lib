import WeilConjectures.AlgebraicGeometry.Curve.RiemannRoch

/-! # Restriction of sections to an effective divisor on a curve

Two statements about lifting global sections along a quotient on a curve. They are the
cohomological input of the large-degree interpolation in the proof of Proposition 5.7.2 of
Ngô, *Le lemme fondamental pour les algèbres de Lie* (printed p. 103): for `deg D` large, the
sections of a line bundle surject onto its truncated values at finitely many points.

* `SurjectiveOfVanishingStatement`: on a noetherian scheme of dimension at most one, if
  `H¹(X, A) = 0` then `H⁰(X, M) ⟶ H⁰(X, coker (f : A ⟶ M))` is surjective.
* `SurjectiveStatement`: on a smooth proper curve with `H⁰(X, 𝒪_X) = k` and genus `g`, for an
  invertible ideal sheaf `J = 𝒪_X(-E)` and an invertible module `M` with
  `deg M - deg E > 2g - 2`, every global section of `M|_E` lifts to a global section of `M`.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.CurveDivisorRestriction

/-- On a noetherian scheme `X` of dimension at most one, let `f : A ⟶ M` be a morphism of
`𝒪_X`-modules with `H¹(X, A) = 0`. Then every global section of `coker f` is the image of a
global section of `M`. -/
def SurjectiveOfVanishingStatement : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X], topologicalKrullDim X ≤ 1 →
    ∀ {A M : X.Modules} (f : A ⟶ M), Subsingleton (A.H 1) →
      Function.Surjective (Scheme.Modules.H.map (cokernel.π f) 0)

/-- On a smooth proper curve `X` over a field `k` with `H⁰(X, 𝒪_X) = k` and genus `g`,
let `J = 𝒪_X(-E)` be an invertible ideal sheaf and `M` an invertible module with
`deg M - deg E > 2g - 2`, where `deg E` is the `k`-dimension of the functions on the closed
subscheme cut out by `J`. Then every global section of the restriction
`M|_E = coker (J ⊗ M ⟶ 𝒪_X ⊗ M)` is the image of a global section of `M`. -/
def SurjectiveStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [Scheme.GlobalSectionsBijective k X] (J : X.IdealSheafData), J.IsInvertible →
    ∀ (M : X.Modules) [M.IsInvertible],
      2 * (Scheme.arithmeticGenus k X : ℤ) - 2 <
          M.degree k - ((J.subschemeι ≫ X ↘ Spec (.of k)).finrankΓ : ℤ) →
        Function.Surjective
          (Scheme.Modules.H.map ((λ_ M).inv ≫ cokernel.π (J.toModulesι ▷ M)) 0)

end Langlands.AlgebraicGeometry.CurveDivisorRestriction
