# Equivariant homomorphisms from the finite levels to a torus

In the proof of Theorem 3.1 of Kaletha (*Rigid inner forms of real and p-adic groups*), every
Galois-equivariant character of the finite level `u_{E/F,n}(K)` is shown to be `a · N_{E/F}`; the
Library holds this as `exists_eq_levelCharacter` (`Rigid/ClassMap/Characters.lean`). The proof of
Theorem 4.8 (§4.6) needs the analogue with values in a torus `S` over `F`: an equivariant
homomorphism `ψ : u_{E/F,n}(K) → S(K)` is determined on the identity coordinate by a cocharacter
`λ ∈ Y = X_*(S)`, `ψ(δ_e(x)) = λ(x)` for `x ∈ μ_n(K)`, and `N_{E/F} λ = ∑_{τ ∈ Γ_{E/F}} τ λ` is
divisible by `n` in `Y`. This module proves that statement and two facts about torsion of tori
that it rests on. Throughout, `K` is a separable closure of `F` (`IsSepClosure F K`) and `F` has
characteristic `0`, so `S_K` is split and `K` contains a primitive `n`-th root of unity.

## Contents

- `exists_isPrimitiveRoot_units_pnat n` and `exists_pow_eq_of_isPrimitiveRoot hζ hy`: a separably
  closed field of characteristic `0` has a primitive `n`-th root of unity `ζ ∈ Kˣ`, and every
  `y ∈ Kˣ` with `y^n = 1` is a power `ζ^k`.
- `basePointsEquiv F K S`: the identification of the rational points of `S_K` with `S(K)`
  (`GaloisPointComparison.baseChangeCoeffEquiv`, typed with the rational points of
  `(baseChanged F K S).toGrp`). `cocharacterEval_eq_basePointsEquiv`: `λ(x)` is the image of
  `CocharacterUniformizer.cocharacterPoints K (baseChanged F K S) λ x`.
- `rationalCharacterEval_cocharacterEval χ λ x`: a character `χ ∈ X^*(S_K)` takes the value
  `x^{⟨χ, λ⟩}` at `λ(x)` (`latticePairing`).
- `exists_eq_zsmul_of_cocharacterEval_eq_one hS n λ h`: for a torus `S` (`hS : IsTorus S.toGrp`),
  `n : ℕ+` and `λ ∈ Y` with `λ(x) = 1` for every `x ∈ Kˣ` with `x^n = 1`, there is `m ∈ Y` with
  `λ = n m`.
- `exists_cocharacterEval_eq_of_pow_eq_one hS hζ t ht`: for a primitive `n`-th root of unity
  `ζ ∈ Kˣ`, every `t ∈ S(K)` with `t^n = 1` is `λ(ζ)` for some `λ ∈ Y`.
- `levelU_pow_order i x`: every element of `u_{E/F,n}(K)` (`LevelU i`) is killed by `n`.
- `levelDelta_eq_mk` and `levelDelta_pow`: `δ_e(x)` (`levelDelta`) is the class of
  `levelRDelta i 1 x`, and `δ_e(x^k) = δ_e(x)^k`.
- `exists_cocharacter_of_levelU hS i ψ hψ`: let `i` be a level `(E/F, n)` and
  `ψ : LevelU i →* S(K)` a homomorphism whose pullback to `u(K)` is equivariant,
  `ψ(p_i(σ u)) = σ ψ(p_i(u))` for `σ ∈ Gal(K/F)` and `u ∈ U F K` (`p_i = levelProj i`; this is
  the hypothesis of `levelDelta_ext`). Then there are `λ, ν ∈ Y` with
  `ψ(δ_e(x)) = cocharacterEval λ x` for every `x` with `x^n = 1`, and
  `∑_{τ : i.Quot} (out τ) λ = n ν`, where `out τ` is the chosen representative
  `Quotient.out τ ∈ Gal(K/F)` and the action is `LocalDuality.torusAction`.

## Proofs

*Kernel of evaluation.* Fix a primitive `n`-th root of unity `ζ`. For a character `χ` of the
split torus `S_K`, `χ(λ(ζ)) = ζ^{⟨χ, λ⟩}` (`CocharacterUniformizer.rationalCharacterEval_cocharacterPoints`),
so `λ(ζ) = 1` gives `n ∣ ⟨χ, λ⟩` for every `χ`. The map `χ ↦ ⟨χ, λ⟩ / n` is then a linear form on
`X^*(S_K)`; since the pairing is perfect, it is `⟨·, m⟩` for a unique cocharacter `m`
(`Geometry.Building.Kottwitz.cocharacterDualEquiv`), and `λ = n m` because both pair the same
way with every character.

*Torsion points.* The cocharacter lattice `Y` of the split torus `S_K` is free of finite rank
(`IsSplitTorus.free_finite_cocharacterLattice`); take a basis `(e_j)` and the basis `(χ_j)` of
`X^*(S_K)` corresponding to the dual basis under the perfect pairing
(`IsSplitTorus.isPerfPair_latticePairing`), so `⟨χ_j, y⟩` is the `j`-th coordinate of `y`. For
`t ∈ S(K)` with `t^n = 1` each `χ_j(t)` is an `n`-th root of unity, `χ_j(t) = ζ^{k_j}`. Put
`λ = ∑ k_j e_j`. The maps `χ ↦ χ(λ(ζ))` and `χ ↦ χ(t)` are additive in `χ` and agree on the
basis `(χ_j)`, so they agree on all characters, and characters separate the rational points of a
split torus (`IsSplitTorus.rationalPoint_ext`); hence `λ(ζ) = t`.

*Equivariant homomorphisms.* The point `ψ(δ_e(ζ))` is killed by `n`, so it is `λ(ζ)` for some
`λ ∈ Y`; since `δ_e(ζ^k) = δ_e(ζ)^k` and every `n`-th root of unity is a power of `ζ`,
`ψ(δ_e(x)) = λ(x)` for all `x ∈ μ_n(K)`. For the norm, let `x ∈ μ_n(K)`. The point of
`R_{E/F}[n](K) = Maps(Γ_{E/F}, μ_n(K))` supported at `τ` with value `x` is
`σ · δ_e(σ⁻¹ x)` for `σ = out τ` (`levelRAction_levelRDelta`), and `δ_e(σ⁻¹x)` lifts to `u(K)`
(`levelDelta_lift`); by the equivariance of `ψ` and of evaluation (`smul_cocharacterEval`), `ψ`
sends this point to `(σ λ)(x)`. The constant map with value `x` is the product of these points
(`prod_levelRDelta`) and lies in the diagonal, so it is trivial in `u_{E/F,n}(K)`. Hence
`∏_τ ((out τ) λ)(x) = 1`, that is, `(∑_τ (out τ) λ)(x) = 1` for every `x ∈ μ_n(K)`, and the
kernel statement gives `∑_τ (out τ) λ = n ν`.
