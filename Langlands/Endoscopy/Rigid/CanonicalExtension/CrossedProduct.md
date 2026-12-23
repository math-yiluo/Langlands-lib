# The crossed product of `Γ` and `u(K)` along a continuous `2`-cocycle

This file builds the extension of `Γ = Gal(K/F)` by `u(K)` attached to a continuous
`u(K)`-valued `2`-cocycle. This is the standard correspondence between `2`-cocycles and group
extensions (Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, Theorem 1.2.4), carried
out for profinite groups with continuous cochains. Kaletha (*Rigid inner forms of real and
p-adic groups*, Ann. of Math. 184 (2016), §3.2, p. 572, source id
`kaletha-rigid-inner-forms-2016`) obtains the canonical extension `W` from a class
`ξ ∈ H²(Γ, u)` in this way.

## Topology of `u(K)`

- `LevelTopology` supplies `isClosed_uSubgroup` and `compactSpace_U`. The compatible
  families form a closed subgroup of the product of the finite discrete levels.
- `continuous_smul_U`: the action `Γ × u(K) → u(K)` is jointly continuous. Each coordinate
  `(σ, x) ↦ σ · x_i` depends on `x` only through the discrete coordinate `x_i`, and is locally
  constant in `σ` by `isLocallyConstant_smul`.

## The crossed product

- `UCocycle F K`: a continuous map `ξ : Γ × Γ → u(K)` with
  `σ ξ(τ, ρ) · ξ(σ, τρ) = ξ(σ, τ) · ξ(στ, ρ)`, the inhomogeneous convention of
  `IsTwoCocycle`. `UCocycle.one_left` and `UCocycle.right_one` give the normalisations
  `ξ(1, τ) = ξ(1, 1)` and `ξ(σ, 1) = σ ξ(1, 1)` implied by the cocycle identity.
- `CrossedProduct ξ`: the set `u(K) × Γ` with the product topology and the multiplication
  `(x, σ)(y, τ) = (x · σ(y) · ξ(σ, τ), στ)`. The unit is `(ξ(1, 1)⁻¹, 1)` and the inverse of
  `(x, σ)` is `(ξ(1, 1)⁻¹ · σ⁻¹(x)⁻¹ · ξ(σ⁻¹, σ)⁻¹, σ⁻¹)`. Associativity is the cocycle
  identity, and the group is built from the left axioms (`Group.ofLeftAxioms`). It is a
  compact, Hausdorff, totally disconnected topological group: multiplication and inversion are
  continuous because `ξ` and the action are.
- `CrossedProduct.incl`: the continuous injective homomorphism `x ↦ (x · ξ(1, 1)⁻¹, 1)`.
  `CrossedProduct.proj`: the projection `(x, σ) ↦ σ`, whose kernel is the image of `incl`.
  `CrossedProduct.sec`: the continuous section `σ ↦ (1, σ)`.
- `eq_incl_mul_sec`, `sec_mul_incl`, `sec_mul_sec`, `conj_incl`: every element is
  `incl(x) · sec(σ)`; `sec(σ) · incl(x) = incl(σ x) · sec(σ)`;
  `sec(σ) · sec(τ) = incl(ξ(σ, τ)) · sec(στ)`; conjugation by `w` acts on `incl(u(K))`
  through the Galois action of `proj w`.
- `UCocycle.toUExtension`: the resulting `UExtension F K`.
- `UCocycle.isCanonical_toUExtension`: if for every level `i = (E/F, n)` and every invariant
  character `a · N_{E/F}` (`n ∣ a [E : F]`) the cocycle
  `(σ, τ) ↦ (a · N_{E/F})(ξ(σ, τ)_i)` has invariant `-a/n`, then `ξ.toUExtension` has the
  canonical class (`UExtension.IsCanonical`). The witness is the section `sec`, whose cocycle
  `sec(σ) sec(τ) sec(στ)⁻¹` is `incl(ξ(σ, τ))` by `sec_mul_sec`.
