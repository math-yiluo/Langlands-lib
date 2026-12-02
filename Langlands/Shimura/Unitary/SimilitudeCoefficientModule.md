# The coefficient system at infinity of the Harris similitude group

The module `Langlands.Shimura.Unitary.SimilitudeCoefficientModule` equips the complex coefficient
system `ξ = ℂ ⊗_L W` of an algebraic representation of the Harris similitude group `GG` with an
action of `GG(ℝ)` and an action of the complexified Lie algebra `𝔤_ℂ`, and proves that the two
are compatible through the adjoint action.

## Setting

The variables are those of `CentralSimpleUnitaryData` (module
`Langlands.Shimura.Unitary.CMData`): `D : CentralSimpleUnitaryData E K A n`, a central simple
algebra `A` over the CM field `K` with an involution of the second kind. `GG` is the similitude
group of `σ = D.rationalInvolution`, so `GG(S) = σ.Points S = {x ∈ (S ⊗_ℚ A)^× : x x* ∈ S^×}`
(Kottwitz 1992, §1, printed p. 654). From the module
`Langlands.Shimura.Unitary.SimilitudeArchimedean`: `𝔤 = D.realLieAlgebra =
{X ∈ ℝ ⊗_ℚ A : X + X* ∈ ℝ · 1}`, its adjoint action `D.realAdjoint`, and
`𝔤_ℂ = D.complexLieAlgebra = ℂ ⊗_ℝ 𝔤`; from `Langlands.Shimura.Unitary.SimilitudeAdelicSmoothFunctions`:
`D.complexAdjoint k = Ad(k) ⊗ 1`, the adjoint action of `k ∈ GG(ℝ)` on `𝔤_ℂ`.

The coefficients are a field `L` with `[Algebra ℚ L]`, an embedding `L → ℂ` given as an instance
`[Algebra L ℂ]`, an `L`-module `W` and an algebraic representation
`ρ : (σ.baseChange L).AlgebraicRepresentation W` of the group over `L` (module
`Langlands.Shimura.Coefficients.Algebraic`). For a number field `L` and an embedding
`j : L →+* ℂ`, the instance `j.toAlgebra` makes `ℂ ⊗_L W` the space `ℂ ⊗_{L,j} W`.

## The complexified Lie algebra inside `ℂ ⊗_ℚ A`

- `D.realLieToComplex : 𝔤 →ₗ[ℝ] ℂ ⊗_ℚ A` is `X ↦ 1 ⊗ X`, the coefficient change along `ℝ → ℂ`;
  its image lies in the Lie algebra of the similitude group over `ℂ`
  (`realLieToComplex_mem`: `X + X* = c` gives `(1 ⊗ X) + (1 ⊗ X)* = c`).
- `D.complexLieLinear : 𝔤_ℂ →ₗ[ℂ] ℂ ⊗_ℚ A` is its complex-linear extension, `z ⊗ X ↦ z (1 ⊗ X)`
  (`complexLieLinear_tmul`), with image in the same Lie algebra (`complexLieLinear_mem`) and
  carrying the bracket of `𝔤_ℂ` to the commutator (`complexLieLinear_lie`).
- `D.complexLieHom : 𝔤_ℂ →ₗ⁅ℂ⁆ (σ.baseChange ℂ).similitudeLieAlgebra` is the resulting Lie algebra
  homomorphism. `complexLieHom_complexAdjoint` shows that it carries `Ad(k) ⊗ 1` to the adjoint
  action of the image of `k` in `GG(ℂ)`.
- `D.complexTowerLie L : 𝔤_ℂ →ₗ⁅ℂ⁆ ((σ.baseChange L).baseChange ℂ).similitudeLieAlgebra` composes
  `complexLieHom` with `towerLie σ L ℂ` (module `Langlands.Shimura.Coefficients.AlgebraicDifferential`),
  which passes from `ℂ ⊗_ℚ A` to `ℂ ⊗_L (L ⊗_ℚ A)`, where the Lie algebra of the group over `L`
  lives.
- `D.injective_algebraMap_complex L`: `ℂ → ℂ ⊗_L (L ⊗_ℚ A)` is injective. `A` is simple
  (`D.simple`), so `ℚ → A` is injective; tensoring with `L` over `ℚ` gives that `L → L ⊗_ℚ A` is
  injective, and tensoring with `ℂ` over `L` gives the claim, since modules over a field are flat
  (Mathlib's `Algebra.TensorProduct.includeLeft_injective`, applied twice). This is the hypothesis under which the differential of `ρ` over `ℂ` is defined on the
  Lie algebra.

## The coefficient system

- `D.coefficientRepresentation ρ : Representation ℂ GG(ℝ) (ℂ ⊗_L W)` is the action of `GG(ℝ)`
  through `ρ` over `ℂ` along `GG(ℝ) → GG(ℂ)`: by `coefficientRepresentation_apply`, `k` acts by
  `ρ.act ℂ` at the image of `k` under `σ.pointsMap` (along `ℝ → ℂ`) followed by
  `σ.towerPoints L ℂ`. It is the Library's `ρ.actVia` along `ℝ → ℂ`, viewed as a representation by
  linear maps. Its restriction to the subgroup `K_∞ = D.archimedeanCentralizer C` of `GG(ℝ)` is
  the action of `K_∞` on `ξ`.
- `D.coefficientLie ρ : 𝔤_ℂ →ₗ⁅ℂ⁆ Module.End ℂ (ℂ ⊗_L W)` is the action of `𝔤_ℂ`: the differential
  `ρ.differential ℂ (D.injective_algebraMap_complex L)` of `ρ` over `ℂ` composed with
  `D.complexTowerLie L`. The differential is defined over the dual numbers `ℂ[ε]` by
  `ρ(1 + εX) y = y + ε dρ(X) y` (Milne, *Algebraic Groups* (2017), 10.18–10.19, printed
  pp. 191–192), and `act_tangentPoint_coefficientLie` states this identity for the image `X` of
  `x ∈ 𝔤_ℂ`. Being a Lie algebra homomorphism, it makes `ξ` a module over `𝔤_ℂ`.
- `coefficientRepresentation_coefficientLie`: for `k ∈ GG(ℝ)` and `x ∈ 𝔤_ℂ`,

  ```text
  ξ(k) ∘ dρ(x) = dρ(Ad(k) x) ∘ ξ(k),
  ```

  which is the compatibility `k · X · k⁻¹ = Ad(k) X` of a `(𝔤, K)`-module, for all of `GG(ℝ)`.
  The proof combines `complexLieHom_complexAdjoint`, `towerLie_pointsAdjoint` and the
  equivariance `differential_pointsAdjoint` of the differential.

## Scope

The module provides the two actions on `ξ` and their compatibility. It does not prove that the
derivative of the action of `K_∞` along its Lie algebra `𝔨` is the restriction of
`D.coefficientLie ρ`, nor continuity of the action of `GG(ℝ)`; both hold because the action is
algebraic and `ξ` is finite-dimensional when `W` is, but they are not formalized here. The
module does not form tensor products of `(𝔤, K_∞)`-modules.
