import Langlands.Stabilization.Local.Archimedean.ArthurCoefficient
import Langlands.Stabilization.Local.Archimedean.HarishChandraCoefficients
import Langlands.Algebra.LieCasimir

/-! # Arthur's differential operator of the Casimir element

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.1.7,
Proposition, printed pp. 994–997: for `d = dim 𝔞_M − dim 𝔞_G ≥ 1` and a regular `γ` in the twisted
torus, the operator `δ^G_M(γ, Ω)` of the Casimir element is multiplication by a function
`C^G_M(γ)`, which is `0` for `d ≥ 2`. At the level of Lie algebras, `δ^G_M(γ, z)` is
`∑_{k,l} c^G_M(Y_k) a_{k,l}(γ, z) ∂_{H_l,⋆}(γ)` (IX.1.6 (1)), where
`z = ∑_{k,l} a_{k,l}(γ, z) Γ_γ(Y_k ⊗ H_l)`; this module records the element
`∑_{k,l} c^G_M(Y_k) a_{k,l}(γ, z) H_l` of `Sym(𝔥)` and states that for `z = Ω` it is the constant
`C^G_M(γ)`. -/

noncomputable section

set_option autoImplicit false

open LieModule Langlands.GMFamily
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe v w

section Definitions

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] (H : LieSubalgebra ℂ L)

local notation "U" => UniversalEnvelopingAlgebra ℂ L

/-- The product map `T(𝔮) → U(𝔤)`; on the symmetric tensors it is the symmetrization
`Sym(𝔮) → U(𝔤)` through which MW regard the elements `Y_k` of `Sym(𝔮)` as elements of `U(𝔤)`. -/
def rootTensorEnveloping : TensorAlgebra ℂ (rootSubmodule H) →ₐ[ℂ] U :=
  TensorAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).toLinearMap ∘ₗ (rootSubmodule H).subtype)

open Classical in
/-- `n_α`: the length of the orbit of the root `χ` under `σ`, that is, the least `n ≥ 1` with
`σⁿ(𝔤_χ) = 𝔤_χ` (`0` if there is none). -/
def twistOrbitLength (σ : L →ₗ[ℂ] L) (χ : H → ℂ) : ℕ :=
  if h : ∃ n : ℕ, 0 < n ∧ (weightSpace L χ : Submodule ℂ L).map (σ ^ n) = weightSpace L χ then
    Nat.find h
  else 0

open Classical in
/-- `(α)(γ)`: the scalar by which `σ^{n_α}` acts on the root space `𝔤_χ` (MW IX.1.4, where
`(α)(γ) = ϵ_α ∏_{m < n_α} θᵐ(α)(t_γ)` is this scalar for `σ = Ad γ`). -/
def twistRootValue (σ : L →ₗ[ℂ] L) (χ : H → ℂ) : ℂ :=
  if h : ∃ c : ℂ, ∀ x ∈ weightSpace L χ, (σ ^ twistOrbitLength H σ χ) x = c • x then
    h.choose
  else 0

variable {H}
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The symbol `∑_{k,l} c^G_M(Y_k) a_{k,l} H_l ∈ Sym(𝔥)` of `δ^G_M(γ, z)` (MW IX.1.6 (1), with
`∂_{H_l,⋆}(γ)` replaced by `H_l`), for coefficients `a` of `z` in the bases `Y` of the symmetric
tensors on `𝔮` and `B` of `Sym(𝔥)`. -/
def RealLeviDatum.arthurSymbol {ιY ιB : Type w} (D : RealLeviDatum L H E) (ν : D.A →ₗ[ℂ] ℂ)
    (Y : Module.Basis ιY ℂ (symmetricTensors (rootSubmodule H)))
    (B : Module.Basis ιB ℂ (SymmetricAlgebra ℂ H)) (a : ιY × ιB →₀ ℂ) : SymmetricAlgebra ℂ H :=
  a.sum fun p c =>
    (c * D.arthurConstant ν (rootTensorEnveloping H (Y p.1 : TensorAlgebra ℂ (rootSubmodule H)))) •
      B p.2

/-- MW's function `C^G_M` (IX.1.7, printed p. 995) at `σ = Ad γ`: `0` if `d ≥ 2`, and for `d = 1`
`C^G_M(γ) = -∑_χ n_χ |χ(X)| (1 - (χ)(γ))⁻¹ (1 - (χ)(γ)⁻¹)⁻¹`, the sum over the roots `χ` of `𝔥`
that do not vanish on `𝔞_M`, where `X` is a unit vector of `𝔞_M` orthogonal to `𝔞_G`. Here
`n_χ |χ(X)|` is the length `|(N_χ)|_{𝔞_M}|` of the projection of `N_χ = ∑_{m < n_χ} σᵐ χ` to
`𝔞_M`, and the sum over all roots replaces MW's sum over orbit representatives weighted by
`n_χ`. -/
def RealLeviDatum.casimirConstant (D : RealLeviDatum L H E) (σ : L →ₗ[ℂ] L) (X : D.a) : ℂ :=
  if D.codim = 1 then
    -∑ᶠ (χ : H → ℂ) (_ : χ ∈ cartanRoots H) (_ : ∃ x : D.a, χ (D.ι x) ≠ 0),
      (twistOrbitLength H σ χ : ℂ) * ((‖χ (D.ι X)‖ : ℝ) : ℂ) *
        ((1 - twistRootValue H σ χ)⁻¹ * (1 - (twistRootValue H σ χ)⁻¹)⁻¹)
  else 0

end Definitions

/-- Mœglin–Waldspurger IX.1.7, Proposition, printed p. 995, at the level of Lie algebras: let `𝔤`
be a finite-dimensional complex Lie algebra with split Cartan subalgebra `𝔥`, Levi data `D` with
`d ≥ 1` whose invariant form `B` is symmetric and nondegenerate, `Ω` its Casimir element, and `σ`
a regular twist of `𝔥` (the adjoint action of a regular `γ` of the twisted torus) preserving `B`
and fixing `𝔞_M` pointwise. For every `z ∈ Ω + Sym(𝔷(𝔤))` (with the Remark after the
Proposition, p. 997), every expansion `z = ∑ a_{k,l} Γ_σ(Y_k ⊗ H_l)` and every point `ν` where all
`θ_P(ν)` are nonzero, `∑_{k,l} c^G_M(Y_k) a_{k,l} H_l = C^G_M(σ)`, for every unit vector `X` of
`𝔞_M` orthogonal to `𝔞_G`. -/
def ArthurCasimirStatement : Prop :=
  ∀ (L : Type v) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L), Langlands.Algebra.HarishChandra.IsSplitCartan H →
    ∀ (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (D : RealLeviDatum L H E) (hB : D.B.Nondegenerate), (∀ x y : L, D.B x y = D.B y x) →
      1 ≤ D.codim →
    ∀ σ : L ≃ₗ⁅ℂ⁆ L, IsRegularTwist H σ →
      (∀ x : D.a, σ ((D.ι x : H) : L) = ((D.ι x : H) : L)) →
      (∀ x y : L, D.B (σ x) (σ y) = D.B x y) →
    ∀ ν : D.A →ₗ[ℂ] ℂ, (∀ S ∈ parabolics D.R D.a, D.theta S ν ≠ 0) →
    ∀ X : D.a, ‖X‖ = 1 → (∀ z ∈ centralSpace D.R, ⟪(X : E), z⟫ = 0) →
    ∀ w ∈ Algebra.adjoin ℂ
        (UniversalEnvelopingAlgebra.ι ℂ '' {x : L | ∀ y : L, ⁅y, x⁆ = 0}),
    ∀ {ιY ιB : Type v} (Y : Module.Basis ιY ℂ (symmetricTensors (rootSubmodule H)))
      (B : Module.Basis ιB ℂ (SymmetricAlgebra ℂ H)) (a : ιY × ιB →₀ ℂ),
      IsHarishChandraExpansion H σ.toLieHom.toLinearMap Y B
        (Langlands.Algebra.LieCasimir.casimir D.B hB + w) a →
      D.arthurSymbol ν Y B a =
        algebraMap ℂ (SymmetricAlgebra ℂ H) (D.casimirConstant σ.toLieHom.toLinearMap X)

end Langlands.Stabilization.Local.Archimedean
