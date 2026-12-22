import Langlands.Stabilization.Local.Archimedean.ArthurCasimir
import Langlands.Stabilization.Local.Archimedean.SingularDerivativeBound
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-! # Arthur's differential operators `δ^G_M(γ, z)` on a twisted torus

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.1.3–IX.1.6,
printed pp. 985–994. Points of the twisted torus near `γ₀` are written `exp(X) γ₀` with
`X = ∑ vᵢ eᵢ` and real coordinates `v`; the adjoint action of `exp(X) γ₀` is
`σ_X = τ(X) ∘ σ₀`. In these coordinates:

* `torusOperator e U` is the invariant operator `∂_U` of `U ∈ Sym(𝔥)`, with
  `∂_{eᵢ} = -∂/∂vᵢ` for the action by left translations;
* `starOperator e D S` is `∂_{S,⋆} = D^{1/2} ∘ ∂_S ∘ D^{-1/2}` (IX.1.4) for `D = D_⋆`, written
  without a square root through `∂_{H,⋆} = ∂_H - ½ (∂_H D) / D`;
* `RealLeviDatum.arthurOperator` is `δ^G_M(γ, z) = ∑_{k,l} c^G_M(Y_k) a_{k,l}(γ, z) ∂_{H_l,⋆}(γ)`
  (IX.1.6 (1), Arthur 1988, Lemma 12.1).

`StarOperatorStatement` is the Lemma of IX.1.4, `ArthurOperatorStatement` the Proposition of
IX.1.3, and `OperatorCoefficientsStatement` their conjunction. -/

noncomputable section

set_option autoImplicit false

open LieModule Filter Topology Langlands.GMFamily
open scoped ContDiff

namespace Langlands.Stabilization.Local.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe v w

section Operators

variable {n : ℕ}

/-- The composite `D₀^{m₀} ∘ D₁^{m₁} ∘ ⋯ ∘ D_{n-1}^{m_{n-1}}` of operators on functions on
`ℝⁿ`. -/
def operatorMonomial
    (D : Fin n → (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (m : Fin n →₀ ℕ) (φ : EuclideanSpace ℝ (Fin n) → ℂ) : EuclideanSpace ℝ (Fin n) → ℂ :=
  (List.finRange n).foldr (fun j ψ => (D j)^[m j] ψ) φ

/-- The operator `P(D₀, …, D_{n-1})` of a complex polynomial `P`, each monomial acting by
`operatorMonomial`. -/
def operatorPolynomial
    (D : Fin n → (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (P : MvPolynomial (Fin n) ℂ) (φ : EuclideanSpace ℝ (Fin n) → ℂ) :
    EuclideanSpace ℝ (Fin n) → ℂ :=
  fun x => ∑ m ∈ P.support, P.coeff m * operatorMonomial D m φ x

/-- `∂_{eⱼ}` for left translations: `(∂_{eⱼ} φ)(v) = -∂φ/∂vⱼ (v)`. -/
def torusPartial (j : Fin n) (φ : EuclideanSpace ℝ (Fin n) → ℂ) :
    EuclideanSpace ℝ (Fin n) → ℂ :=
  fun x => -euclideanPartial j φ x

/-- `∂_{eⱼ,⋆} = D^{1/2} ∘ ∂_{eⱼ} ∘ D^{-1/2} = ∂_{eⱼ} - ½ (∂_{eⱼ} D) / D`, the second form
being independent of a square root of `D`. -/
def starPartial (D : EuclideanSpace ℝ (Fin n) → ℂ) (j : Fin n)
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) : EuclideanSpace ℝ (Fin n) → ℂ :=
  fun x => -euclideanPartial j φ x + (1 / 2 : ℂ) * (euclideanPartial j D x / D x) * φ x

variable {H : Type v} [AddCommGroup H] [Module ℂ H]

/-- The constant-coefficient operator `∂_U` of `U ∈ Sym(𝔥)` in the coordinates of the basis
`e` of `𝔥`. -/
def torusOperator (e : Module.Basis (Fin n) ℂ H) (U : SymmetricAlgebra ℂ H)
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) : EuclideanSpace ℝ (Fin n) → ℂ :=
  operatorPolynomial torusPartial (SymmetricAlgebra.equivMvPolynomial e U) φ

/-- The operator `∂_{S,⋆} = D^{1/2} ∘ ∂_S ∘ D^{-1/2}` of `S ∈ Sym(𝔥)` (MW IX.1.4, p. 987). -/
def starOperator (e : Module.Basis (Fin n) ℂ H) (D : EuclideanSpace ℝ (Fin n) → ℂ)
    (S : SymmetricAlgebra ℂ H) (φ : EuclideanSpace ℝ (Fin n) → ℂ) :
    EuclideanSpace ℝ (Fin n) → ℂ :=
  operatorPolynomial (starPartial D) (SymmetricAlgebra.equivMvPolynomial e S) φ

end Operators

section Torus

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L} {n : ℕ}

/-- The point `X = ∑ vᵢ eᵢ` of `𝔥` with real coordinates `v`. -/
def torusPoint (e : Module.Basis (Fin n) ℂ H) (v : EuclideanSpace ℝ (Fin n)) : H :=
  ∑ i, ((v i : ℝ) : ℂ) • e i

/-- The adjoint action `σ_X = τ(X) ∘ σ₀` of the point `exp(X) γ₀` of the twisted torus. -/
def torusTwist (σ₀ : L ≃ₗ⁅ℂ⁆ L) (τ : H → L ≃ₗ⁅ℂ⁆ L) (X : H) : L →ₗ[ℂ] L :=
  (σ₀.trans (τ X)).toLieHom.toLinearMap

variable (H) in
/-- The regular points `v`: those with `σ_X` regular, `X = ∑ vᵢ eᵢ`. -/
def torusRegular (σ₀ : L ≃ₗ⁅ℂ⁆ L) (τ : H → L ≃ₗ⁅ℂ⁆ L) (e : Module.Basis (Fin n) ℂ H) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {v | IsRegularTwist H (σ₀.trans (τ (torusPoint e v)))}

/-- `D_⋆` in the coordinates `v`: `v ↦ D_⋆(σ_X)`, `X = ∑ vᵢ eᵢ`. -/
def torusDiscriminant (σ₀ : L ≃ₗ⁅ℂ⁆ L) (τ : H → L ≃ₗ⁅ℂ⁆ L) (e : Module.Basis (Fin n) ℂ H)
    (v : EuclideanSpace ℝ (Fin n)) : ℂ :=
  starDiscriminant H (torusTwist σ₀ τ (torusPoint e v))

/-- The function `X ↦ (∑_μ c_μ exp μ(X)) / D_⋆(σ_X)^m` on `𝔥`, a rational function on the
complex twisted torus with poles only where `D_⋆` vanishes. -/
def twistedRational (σ₀ : L ≃ₗ⁅ℂ⁆ L) (τ : H → L ≃ₗ⁅ℂ⁆ L) (m : ℕ) (c : (H → ℂ) →₀ ℂ)
    (X : H) : ℂ :=
  (c.sum fun μ cμ => cμ * Complex.exp (μ X)) / starDiscriminant H (torusTwist σ₀ τ X) ^ m

variable (H) in
/-- The roots `χ` that are positive for `X₀`: `Re χ(X₀) > 0`. -/
abbrev positiveRoots (X₀ : H) : Type v :=
  {χ : H → ℂ // χ ∈ cartanRoots H ∧ 0 < (χ X₀).re}

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Arthur's operator `δ^G_M(γ, z)` at the point `v` (MW IX.1.6 (1)):
`(δ φ)(v) = ∑_{k,l} c^G_M(Y_k) a_{k,l}(v) (∂_{B_l,⋆} φ)(v)`, where
`z = ∑_{k,l} a_{k,l}(v) Γ_{σ_X}(Y_k ⊗ B_l)`; that is, `∂_{S,⋆}` for the symbol
`S = D.arthurSymbol ν Y B (a v)` frozen at `v`. -/
def RealLeviDatum.arthurOperator {ιY ιB : Type w} (D : RealLeviDatum L H E)
    (ν : D.A →ₗ[ℂ] ℂ) (Y : Module.Basis ιY ℂ (symmetricTensors (rootSubmodule H)))
    (B : Module.Basis ιB ℂ (SymmetricAlgebra ℂ H)) (σ₀ : L ≃ₗ⁅ℂ⁆ L) (τ : H → L ≃ₗ⁅ℂ⁆ L)
    (e : Module.Basis (Fin n) ℂ H) (a : EuclideanSpace ℝ (Fin n) → ιY × ιB →₀ ℂ)
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (v : EuclideanSpace ℝ (Fin n)) : ℂ :=
  starOperator e (torusDiscriminant σ₀ τ e) (D.arthurSymbol ν Y B (a v)) φ v

end Torus

/-- Mœglin–Waldspurger IX.1.4, Lemma, printed p. 987: let `𝔥` be a split Cartan subalgebra of a
finite-dimensional complex Lie algebra, `σ₀` normalize `𝔥`, `τ(X)` be the adjoint action of
`exp X`, and `e` a basis of `𝔥`. For every positive system (the roots positive at a real-regular
`X₀`), every basis `B` of `Sym(𝔥)` and every `S ∈ Sym(𝔥)`, there are finitely many `U = B_u`
and polynomials `p_u` in the functions `(1 - (χ)(γ))⁻¹` of the positive roots `χ` such that
`∂_{S,⋆} = ∑_u p_u ∂_U` on smooth functions on the regular set. -/
def StarOperatorStatement : Prop :=
  ∀ (L : Type v) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L), Langlands.Algebra.HarishChandra.IsSplitCartan H →
    ∀ σ₀ : L ≃ₗ⁅ℂ⁆ L, (∀ h : L, h ∈ H → σ₀ h ∈ H) →
    ∀ τ : H → L ≃ₗ⁅ℂ⁆ L, (∀ X : H, IsWeightExponential H X (τ X)) →
    ∀ (n : ℕ) (e : Module.Basis (Fin n) ℂ H) (X₀ : H),
      Langlands.Algebra.HarishChandra.IsRealRegular H X₀ →
    ∀ {ιB : Type v} (B : Module.Basis ιB ℂ (SymmetricAlgebra ℂ H)) (S : SymmetricAlgebra ℂ H),
    ∃ (s : Finset ιB) (p : ιB → MvPolynomial (positiveRoots H X₀) ℂ),
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℂ, ContDiffOn ℝ ∞ φ (torusRegular H σ₀ τ e) →
      ∀ v ∈ torusRegular H σ₀ τ e,
        starOperator e (torusDiscriminant σ₀ τ e) S φ v =
          ∑ u ∈ s, MvPolynomial.eval
              (fun χ : positiveRoots H X₀ =>
                (1 - twistRootValue H (torusTwist σ₀ τ (torusPoint e v)) χ.1)⁻¹) (p u) *
            torusOperator e (B u) φ v

/-- Mœglin–Waldspurger IX.1.3, Proposition, printed p. 986 (proved in IX.1.6, pp. 992–994): let
`𝔥` be a split Cartan subalgebra of a finite-dimensional complex Lie algebra, `D` Levi data with
`d ≥ 1` (that is, `M ≠ G`), `ν` a point where every `θ_P(ν)` is nonzero, `σ₀` normalize `𝔥`,
`τ(X)` be the adjoint action of `exp X`, `e` a basis of `𝔥` and `z` central in `U(𝔤)`, with
expansions `z = ∑ a_{k,l}(v) Γ_{σ_X}(Y_k ⊗ B_l)` at the regular points. Then
`δ^G_M(γ, z) = ∑_u q_u ∂_{B_u}` on smooth functions on the regular set, for finitely many `u`,
where
(i) each `q_u` is `P_u / D_⋆^{m_u}` with `P_u` a finite sum of exponentials `exp μ(X)` of elements
`μ` of the root lattice that vanish on `(1 - σ₀) 𝔥`: the restriction of a regular rational
function on `T̃'_reg(ℂ)`;
(ii) for every positive system, this rational function tends to `0` along `X + Yⱼ`, for every
`X` and all `σ₀`-fixed `Yⱼ` with `Re χ(Yⱼ) → ∞` for every positive root `χ` and `σ_{X+Yⱼ}`
regular. -/
def ArthurOperatorStatement : Prop :=
  ∀ (L : Type v) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L), Langlands.Algebra.HarishChandra.IsSplitCartan H →
    ∀ (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (D : RealLeviDatum L H E), 1 ≤ D.codim →
    ∀ ν : D.A →ₗ[ℂ] ℂ, (∀ S ∈ parabolics D.R D.a, D.theta S ν ≠ 0) →
    ∀ σ₀ : L ≃ₗ⁅ℂ⁆ L, ∀ hσ₀ : (∀ h : L, h ∈ H → σ₀ h ∈ H),
    ∀ τ : H → L ≃ₗ⁅ℂ⁆ L, (∀ X : H, IsWeightExponential H X (τ X)) →
    ∀ (n : ℕ) (e : Module.Basis (Fin n) ℂ H),
    ∀ z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L),
    ∀ {ιY ιB : Type v} (Y : Module.Basis ιY ℂ (symmetricTensors (rootSubmodule H)))
      (B : Module.Basis ιB ℂ (SymmetricAlgebra ℂ H))
      (a : EuclideanSpace ℝ (Fin n) → ιY × ιB →₀ ℂ),
      (∀ v ∈ torusRegular H σ₀ τ e,
        IsHarishChandraExpansion H (torusTwist σ₀ τ (torusPoint e v)) Y B z (a v)) →
    ∃ (s : Finset ιB) (q : ιB → EuclideanSpace ℝ (Fin n) → ℂ) (m : ιB → ℕ)
      (P : ιB → (H → ℂ) →₀ ℂ),
      (∀ φ : EuclideanSpace ℝ (Fin n) → ℂ, ContDiffOn ℝ ∞ φ (torusRegular H σ₀ τ e) →
        ∀ v ∈ torusRegular H σ₀ τ e,
          D.arthurOperator ν Y B σ₀ τ e a φ v = ∑ u ∈ s, q u v * torusOperator e (B u) φ v) ∧
      (∀ u, ∀ v ∈ torusRegular H σ₀ τ e,
        q u v = twistedRational σ₀ τ (m u) (P u) (torusPoint e v)) ∧
      (∀ u, ∀ μ ∈ (P u).support, μ ∈ AddSubgroup.closure (cartanRoots H) ∧
        ∀ X : H, μ ⟨σ₀ (X : L), hσ₀ X X.2⟩ = μ X) ∧
      (∀ u, ∀ X₀ : H, Langlands.Algebra.HarishChandra.IsRealRegular H X₀ →
        ∀ (X : H) (Yⱼ : ℕ → H), (∀ j, σ₀ (Yⱼ j : L) = Yⱼ j) →
        (∀ χ ∈ cartanRoots H, 0 < (χ X₀).re → Tendsto (fun j => (χ (Yⱼ j)).re) atTop atTop) →
        (∀ j, IsRegularTwist H (σ₀.trans (τ (X + Yⱼ j)))) →
        Tendsto (fun j => twistedRational σ₀ τ (m u) (P u) (X + Yⱼ j)) atTop (𝓝 0))

/-- Mœglin–Waldspurger IX.1.3, Proposition, and IX.1.4, Lemma, printed pp. 986–987: the
coefficients `b(U; S)` of `∂_{S,⋆}` and `q^G_M(U; z)` of `δ^G_M(z)` in the operators `∂_U`. -/
def OperatorCoefficientsStatement : Prop :=
  StarOperatorStatement.{v} ∧ ArthurOperatorStatement.{v}

end Langlands.Stabilization.Local.Archimedean
