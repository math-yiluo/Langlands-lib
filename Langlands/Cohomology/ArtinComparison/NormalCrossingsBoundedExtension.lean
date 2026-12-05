import Langlands.AlgebraicGeometry.PointManifold.SmoothSchemeTangent
import Langlands.Cohomology.ArtinComparison.NormalCrossingsRiemannExistence

/-! # Bounded holomorphic functions on finite coverings of normal crossings complements

Let `j : X ⟶ R` be an open immersion of complex schemes whose image is the complement of a
strict normal crossings divisor, and `π : T ⟶ X(ℂ)` a covering map with finite fibres. Following
SGA 1, Exposé XII, proof of Théorème 5.1, step c), the bounded holomorphic functions on `T` near
the points of `R(ℂ)` form a sheaf of algebras on `R(ℂ)`, the direct image of the structure sheaf
of the finite normal covering of `R(ℂ)` extending `T`.

`HasLocallyFreeBoundedFunctions j π` says that this sheaf is a locally free module of finite rank
over the sheaf of holomorphic functions on `R(ℂ)`. This file states two results and proves that
together they imply `NormalCrossingsComplementRiemannExistenceStatement`:

* `NormalCrossingsLocallyFreeBoundedFunctionsStatement`: the local analysis of step c), the
  Kummer local models together with the Riemann extension theorem, gives local freeness;
* `LocallyFreeBoundedFunctionsAlgebraizationStatement`: when `R` is smooth and proper, GAGA
  (SGA 1, Exposé XII, Théorème 4.4 and Corollaire 4.6) algebraizes such a covering.

This file states both and proves neither. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open Langlands.AlgebraicGeometry (IsStrictNormalCrossingsComplement)
open Langlands.AlgebraicGeometry.PointTopology (rationalPointEquiv schemePointTopCatFunctor)

namespace Langlands.Cohomology.ArtinComparison

/-- The value at a complex point `y` of a section `a` of the structure sheaf over a Zariski open
`U`; it is `0` when `y` does not lie in `U`. -/
def complexLocalValue (Y : Over (Spec (.of ℂ))) (U : Y.left.Opens) (a : Γ(Y.left, U))
    (y : complexPoints Y) : ℂ :=
  Langlands.AlgebraicGeometry.PointManifold.localValue Y U a ((rationalPointEquiv ℂ Y).symm y)

/-- A function `f` on the complex points of a complex scheme is complex analytic at `y` if, near
`y`, it is an analytic function of finitely many sections of the structure sheaf over a Zariski
open containing `y`. Sections enter only through their scalar values at complex points, so this
is a condition on scalar functions: for a reduced complex variety it is holomorphy on the
associated analytic space (Serre, GAGA, n° 1 and n° 5), and for a scheme locally of finite type
over `ℂ` it describes the holomorphic functions on the reduced analytic space. It forgets
nilpotents: on `Spec ℂ[ε]/(ε²)` the germs it allows form `ℂ`, while the analytic structure sheaf
keeps `ε`. The statements of this module use it only near points where the scheme is smooth. -/
def IsComplexAnalyticAt {Y : Over (Spec (.of ℂ))} (f : complexPoints Y → ℂ)
    (y : complexPoints Y) : Prop :=
  ∃ (U : Y.left.Opens) (_ : ((rationalPointEquiv ℂ Y).symm y).left (IsLocalRing.closedPoint ℂ) ∈ U)
    (m : ℕ) (a : Fin m → Γ(Y.left, U)) (F : (Fin m → ℂ) → ℂ),
    AnalyticAt ℂ F (fun i => complexLocalValue Y U (a i) y) ∧
      ∀ᶠ y' in 𝓝 y, f y' = F (fun i => complexLocalValue Y U (a i) y')

/-- For `j : X ⟶ R` and `π : T ⟶ X(ℂ)`, a function `f : T → ℂ` is a bounded holomorphic function
over a set `V ⊆ R(ℂ)` if it is holomorphic at every point `t` of `T` lying over `V` (near `t` it
is the pullback along `π` of a function complex analytic at `π t`), and every point of `V` has a
neighbourhood `N` such that `f` is bounded on the points of `T` lying over `N ∩ V`. -/
def IsBoundedCoveringFunctionOn {X R : Over (Spec (.of ℂ))} (j : X ⟶ R) {T : TopCat}
    (π : T ⟶ complexPoints X) (V : Set (complexPoints R)) (f : T → ℂ) : Prop :=
  (∀ t : T, (π ≫ (schemePointTopCatFunctor ℂ ℂ).map j) t ∈ V →
    ∃ g : complexPoints X → ℂ, IsComplexAnalyticAt g (π t) ∧ f =ᶠ[𝓝 t] fun t' => g (π t')) ∧
  ∀ r ∈ V, ∃ N ∈ 𝓝 r, ∃ C : ℝ, ∀ t : T,
    (π ≫ (schemePointTopCatFunctor ℂ ℂ).map j) t ∈ N ∩ V → ‖f t‖ ≤ C

/-- The bounded holomorphic functions on `T` form a locally free module of finite rank over the
holomorphic functions on `R(ℂ)`: every point of `R(ℂ)` has an open neighbourhood `V` with
bounded holomorphic functions `e₁, …, e_d` over `V` such that, over every open `V' ⊆ V`, every
bounded holomorphic function is uniquely `∑ aᵢ(ρ t) eᵢ(t)` with `aᵢ` complex analytic on `V'`.
Here `ρ : T → R(ℂ)` is `π` followed by the map `X(ℂ) → R(ℂ)` induced by `j`. -/
def HasLocallyFreeBoundedFunctions {X R : Over (Spec (.of ℂ))} (j : X ⟶ R) {T : TopCat}
    (π : T ⟶ complexPoints X) : Prop :=
  ∀ r : complexPoints R, ∃ (V : Set (complexPoints R)) (_ : IsOpen V) (_ : r ∈ V) (d : ℕ)
    (e : Fin d → T → ℂ), (∀ i, IsBoundedCoveringFunctionOn j π V (e i)) ∧
    ∀ V' ⊆ V, IsOpen V' →
      (∀ f : T → ℂ, IsBoundedCoveringFunctionOn j π V' f →
        ∃ a : Fin d → complexPoints R → ℂ, (∀ i, ∀ r' ∈ V', IsComplexAnalyticAt (a i) r') ∧
          ∀ t : T, (π ≫ (schemePointTopCatFunctor ℂ ℂ).map j) t ∈ V' →
            f t = ∑ i, a i ((π ≫ (schemePointTopCatFunctor ℂ ℂ).map j) t) * e i t) ∧
      ∀ a : Fin d → complexPoints R → ℂ, (∀ i, ∀ r' ∈ V', IsComplexAnalyticAt (a i) r') →
        (∀ t : T, (π ≫ (schemePointTopCatFunctor ℂ ℂ).map j) t ∈ V' →
          ∑ i, a i ((π ≫ (schemePointTopCatFunctor ℂ ℂ).map j) t) * e i t = 0) →
        ∀ i, ∀ r' ∈ V', a i r' = 0

/-- Local freeness of bounded holomorphic functions near a strict normal crossings boundary: if
`j : X ⟶ R` is an open immersion of complex schemes whose image is the complement of a strict
normal crossings divisor, then for every covering map `π : T ⟶ X(ℂ)` with finite fibres, the
bounded holomorphic functions on `T` form a locally free module of finite rank over the
holomorphic functions on `R(ℂ)`. -/
def NormalCrossingsLocallyFreeBoundedFunctionsStatement : Prop :=
  ∀ (X R : Over (Spec (.of ℂ))) (j : X ⟶ R), IsStrictNormalCrossingsComplement j →
    ∀ (T : TopCat) (π : T ⟶ complexPoints X),
      IsCoveringMap π → (∀ x, Finite {t : T // π t = x}) → HasLocallyFreeBoundedFunctions j π

/-- Algebraization of coverings with locally free bounded holomorphic functions, a consequence
of GAGA for the smooth proper scheme `R`: let `j : X ⟶ R` be an open immersion whose image is the
complement of a strict normal crossings divisor, with `R` smooth and proper over `ℂ`. Then every
surjective covering map `π : T ⟶ X(ℂ)` with finite fibres whose bounded holomorphic functions
form a locally free module over the holomorphic functions on `R(ℂ)` is isomorphic over `X(ℂ)` to
the complex points of a finite étale `X`-scheme. -/
def LocallyFreeBoundedFunctionsAlgebraizationStatement : Prop :=
  ∀ (X R : Over (Spec (.of ℂ))) [Smooth X.hom] [Smooth R.hom] [IsProper R.hom] (j : X ⟶ R),
    IsStrictNormalCrossingsComplement j →
    ∀ (T : TopCat) (π : T ⟶ complexPoints X),
      IsCoveringMap π → Function.Surjective π → (∀ x, Finite {t : T // π t = x}) →
        HasLocallyFreeBoundedFunctions j π →
          ∃ (U : X.left.Etale) (_ : IsFinite U.hom) (e : ((classicalSiteMap X).obj U).left ≅ T),
            e.hom ≫ π = ((classicalSiteMap X).obj U).hom

/-- Riemann existence for complements of strict normal crossings divisors follows from local
freeness of bounded holomorphic functions and its algebraization. -/
theorem normalCrossingsComplementRiemannExistence_of_boundedFunctions
    (hext : NormalCrossingsLocallyFreeBoundedFunctionsStatement)
    (halg : LocallyFreeBoundedFunctionsAlgebraizationStatement) :
    NormalCrossingsComplementRiemannExistenceStatement := by
  intro X R _ _ _ j hj T π hπ hs hf
  exact halg X R j hj T π hπ hs hf (hext X R j hj T π hπ hf)

end Langlands.Cohomology.ArtinComparison
