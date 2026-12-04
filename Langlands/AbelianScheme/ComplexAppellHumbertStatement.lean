import Langlands.AbelianScheme.ComplexWeilForm
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicPolarizationLocus.MumfordLaws

/-! # Appell–Humbert data of line bundles on complex abelian schemes

Along the actual exponential `exp : ℂ^d → A(ℂ)`, a line bundle `L` on a complex
abelian scheme pulls back to a holomorphic line bundle on `ℂ^d`, which is
trivial. A trivialization assigns to every algebraic local section of `L` a
holomorphic function on the preimage of its open set. The Appell–Humbert
theorem says that the trivialization can be chosen so that these functions
transform under the periods by Mumford's canonical factor of automorphy. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard PolarizedFiniteLevel

/-- An integral alternating form on a lattice `Λ ⊂ ℂ^d`: a real alternating form
on `ℂ^d`, invariant under multiplication by `i`, whose values on `Λ` are the
integers given by an integral bilinear form. These are the imaginary parts of the
Hermitian forms in the Appell–Humbert theorem. -/
structure ComplexIntegralAlternatingForm {d : ℕ} (Λ : Submodule ℤ (Fin d → ℂ)) where
  integralForm : LinearMap.BilinForm ℤ Λ
  realForm : LinearMap.BilinForm ℝ (Fin d → ℂ)
  integral_agreement (v w : Λ) :
    realForm (v : Fin d → ℂ) (w : Fin d → ℂ) = (integralForm v w : ℝ)
  alternating : realForm.IsAlt
  complex_invariant (x y : Fin d → ℂ) :
    realForm (Complex.I • x) (Complex.I • y) = realForm x y

/-- The form `H(x, y) = E(i x, y) + i E(x, y)`. When `E` is alternating and
invariant under `i`, it is the Hermitian form with imaginary part `E`, complex
linear in `x`. -/
def appellHumbertHermitian {d : ℕ} (E : LinearMap.BilinForm ℝ (Fin d → ℂ))
    (x y : Fin d → ℂ) : ℂ :=
  (E (Complex.I • x) y : ℂ) + Complex.I * (E x y : ℂ)

/-- The canonical-factor expression `e_l(z) = α(l) exp(π H(z, l) + (π / 2) H(l, l))`
with `H = appellHumbertHermitian E`, defined for arbitrary `E` and `α`. It is
Mumford's factor of automorphy of the line bundle `L(H, α)` when `E` is
alternating, invariant under `i` and integral on `Λ` and `α` is a unitary
semicharacter for `E`: `|α(l)| = 1` and
`α(l₁ + l₂) = exp(π i E(l₁, l₂)) α(l₁) α(l₂)`. -/
def appellHumbertFactor {d : ℕ} {Λ : Submodule ℤ (Fin d → ℂ)}
    (E : LinearMap.BilinForm ℝ (Fin d → ℂ)) (α : Λ → ℂ) (l : Λ) (z : Fin d → ℂ) : ℂ :=
  α l * Complex.exp ((Real.pi : ℂ) * appellHumbertHermitian E z l +
    (Real.pi : ℂ) / 2 * appellHumbertHermitian E l l)

/-- The scheme point of `A` underlying the complex point `exp z`. -/
abbrev ComplexExponential.expPoint {A : AbelianScheme ComplexBase} (u : ComplexExponential A)
    (z : Fin u.dimension → ℂ) : A.X.left :=
  (u.exp z).toMul.left (IsLocalRing.closedPoint ℂ)

/-- A holomorphic trivialization of the pullback of a line bundle along the actual
exponential, recorded through the coordinates of algebraic local sections. A
section `e` of `L` over `U` has the coordinate function `coord U e`, holomorphic
where `exp z` lies in `U`; coordinates are additive, multiply by the value of a
regular function, are compatible with restriction, and some section has a nonzero
coordinate at every `z`. Values at `z` with `exp z ∉ U` carry no meaning. -/
structure ExponentialCoordinate {A : AbelianScheme ComplexBase} (u : ComplexExponential A)
    (L : LineBundle A.X.left) where
  coord : ∀ U : A.X.left.Opens, Γ(L.obj, U) → (Fin u.dimension → ℂ) → ℂ
  add (U : A.X.left.Opens) (e₁ e₂ : Γ(L.obj, U)) (z : Fin u.dimension → ℂ)
      (hz : u.expPoint z ∈ U) :
    coord U (e₁ + e₂) z = coord U e₁ z + coord U e₂ z
  smul (U : A.X.left.Opens) (a : Γ(A.X.left, U)) (e : Γ(L.obj, U)) (z : Fin u.dimension → ℂ)
      (hz : u.expPoint z ∈ U) :
    coord U (a • e) z = complexLocalValue A (u.exp z) U a * coord U e z
  restrict (U V : A.X.left.Opens) (h : V ≤ U) (e : Γ(L.obj, U)) (z : Fin u.dimension → ℂ)
      (hz : u.expPoint z ∈ V) :
    coord V (L.obj.presheaf.map (homOfLE h).op e) z = coord U e z
  analyticAt (U : A.X.left.Opens) (e : Γ(L.obj, U)) (z : Fin u.dimension → ℂ)
      (hz : u.expPoint z ∈ U) :
    AnalyticAt ℂ (coord U e) z
  nondegenerate (z : Fin u.dimension → ℂ) :
    ∃ (U : A.X.left.Opens) (e : Γ(L.obj, U)), u.expPoint z ∈ U ∧ coord U e z ≠ 0

/-- The trivialization presents `L` as Mumford's `L(H, α)`, where `H` is the
Hermitian form with imaginary part `E = F.realForm`, integral on the periods: the
coordinate functions transform under every period `l` by the canonical-factor
expression `e_l(z)`, and `α` takes values of absolute value one. Comparing the
transformation law for `l₁ + l₂` with its two-step application at a point where
some coordinate is nonzero shows that `α` is a semicharacter for `E`, so `e_l(z)`
is then Mumford's factor of automorphy. -/
def ExponentialCoordinate.IsAppellHumbert {A : AbelianScheme ComplexBase}
    {u : ComplexExponential A} {L : LineBundle A.X.left} (c : ExponentialCoordinate u L)
    (F : ComplexIntegralAlternatingForm u.periodLattice) (α : u.periodLattice → ℂ) : Prop :=
  (∀ l, ‖α l‖ = 1) ∧
    ∀ (U : A.X.left.Opens) (e : Γ(L.obj, U)) (l : u.periodLattice) (z : Fin u.dimension → ℂ),
      u.expPoint z ∈ U →
        c.coord U e (z + (l : Fin u.dimension → ℂ)) =
          appellHumbertFactor F.realForm α l z * c.coord U e z

/-- Appell–Humbert existence: every line bundle on a complex abelian scheme has a
trivialization along the actual exponential with canonical factor of automorphy
for some integral alternating form and some unitary `α`. -/
def ComplexAppellHumbertExistenceStatement : Prop :=
  ∀ (A : AbelianScheme ComplexBase) (u : ComplexExponential A) (L : LineBundle A.X.left),
    ∃ (F : ComplexIntegralAlternatingForm u.periodLattice) (α : u.periodLattice → ℂ)
      (c : ExponentialCoordinate u L), c.IsAppellHumbert F α

/-- There is one sign `σ = ± 1` such that the finite Weil values of the Mumford
homomorphism of an ample line bundle with Appell–Humbert data `(F, α)` are
computed, with the sign `σ`, by the integral form of `F`. -/
def ComplexAppellHumbertWeilStatement : Prop :=
  ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
    ∀ (P : Prerequisites.{0}) (A : AbelianScheme ComplexBase) (u : ComplexExponential A)
      (W : DualWitness A) (L : LineBundle A.X.left), L.IsAmple →
      ∀ (F : ComplexIntegralAlternatingForm u.periodLattice) (α : u.periodLattice → ℂ)
        (c : ExponentialCoordinate u L), c.IsAppellHumbert F α →
        IsComplexWeilForm P u W σ (lineBundleMumford P A W L) F.integralForm

/-- The Hermitian form of the Appell–Humbert data of an ample line bundle is
positive definite: `H(x, x) = E(i x, x) > 0` for every nonzero `x`. -/
def ComplexAppellHumbertAmplePositiveStatement : Prop :=
  ∀ (A : AbelianScheme ComplexBase) (u : ComplexExponential A) (L : LineBundle A.X.left),
    L.IsAmple →
      ∀ (F : ComplexIntegralAlternatingForm u.periodLattice) (α : u.periodLattice → ℂ)
        (c : ExponentialCoordinate u L), c.IsAppellHumbert F α →
        ∀ x : Fin u.dimension → ℂ, x ≠ 0 → 0 < F.realForm (Complex.I • x) x

end Langlands.AbelianScheme
