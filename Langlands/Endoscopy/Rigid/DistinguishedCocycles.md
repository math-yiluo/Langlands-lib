# A power-compatible family of `2`-cocycles with invariants `1/n`

This file supplies the cocycles from which
[`DistinguishedExtensionProof`](DistinguishedExtensionProof.md) builds Kottwitz's distinguished
extension of `Γ` by `𝔻` (T. Kaletha, *Rigid inner forms vs isocrystals*, J. Eur. Math. Soc. 20
(2018), §3.1, display (3.1), cited from arXiv 1502.00650v2, source id
`kaletha-rigid-vs-isocrystals-1502-00650-v2`). The source obtains the distinguished class from
`H²(Γ, 𝕞) = lim H²(Γ, μ_n) = ℤ̂`. This file works directly with cocycles instead. It shows that
the level-wise invariants `1/[Γ : N]` can be realized by one family of `Kˣ`-valued cocycles that
satisfies the transition relations of `𝔻` exactly, not just up to coboundaries.

Throughout, `K/F` is a Galois extension with group `Γ = Gal(K/F)` (Krull topology), and cocycles
are the locally constant multiplicative inhomogeneous cocycles `IsTwoCocycle` of
`Langlands.Endoscopy.Rigid.GerbeStatement`. All declarations are in the namespace
`Langlands.Endoscopy.Rigid.Distinguished`.

## Cocycle algebra

- `isTwoCocycle_mul`, `isTwoCocycle_pow`, `isTwoCocycle_inv`, `isTwoCocycle_one`: cocycles form
  a group under pointwise operations (for any group `G` with a topology acting on a commutative
  group `A`).
- `coboundary b σ τ = σ b(τ) · b(στ)⁻¹ · b(σ)`, the convention of `IsTwoCoboundary`.
  `coboundary_cocycle` gives its cocycle identity, and `isTwoCocycle_coboundary` shows it is a
  cocycle when `b : Γ → Kˣ` is locally constant. Local constancy of `(σ, τ) ↦ σ b(τ)` comes
  from `isLocallyConstant_smul_units`, the case `Kˣ` of `isLocallyConstant_ρ_apply`.

## Classes in `H²(Γ, Kˣ)`

`unitsClass c` is the class `cohomologyπ (mulRep Kˣ) 2 (cocycleOfFun c hc)` of a cocycle `c`, and
`0` when `c` is not a cocycle (`unitsClass_of`). It is additive in the following sense:
`unitsClass_mul` (pointwise products go to sums, through `cocycles_ext` and `cochainOf_add`),
`unitsClass_pow`, `unitsClass_inv`, `unitsClass_one`. It vanishes exactly on coboundaries
(`unitsClass_eq_zero`, `isTwoCoboundary_of_unitsClass_eq_zero`, both from
`isTwoCoboundary_iff`). It is onto (`exists_unitsClass_eq`, from `cohomologyπ_surjective` and
`cocycleOfFun_cochainOf`).

`exists_root_cocycle` extracts roots. Suppose every element of `Kˣ` has a `k`-th root, `c` is a
cocycle and `k · x = [c]`. Take a cocycle `e` of class `x`. Then `e^k c⁻¹` is a coboundary
`∂b`. For a choice of roots `β(σ)^k = b(σ)⁻¹`, `β` is locally constant because it factors
through `b`. The cocycle `e · ∂β` has class `x` and `(e · ∂β)^k = c` exactly.

`normalize c (σ, τ) = c(σ, τ) · (σ c(1, 1))⁻¹` multiplies `c` by the coboundary of the constant
`c(1, 1)⁻¹`. So it is a cocycle of the same class with value `1` at `(1, 1)`
(`isTwoCocycle_normalize`, `unitsClass_normalize`, `normalize_one_one`). It commutes with
powers (`normalize_pow`) and fixes normalized cocycles (`normalize_of_one_one`).

## The chain and the degree cocycles

Fix an additive isomorphism `inv : H²(Γ, Kˣ) ≃+ ℚ/ℤ` (`RationalModIntegers`). Assume `hdiv`:
every element of `Kˣ` has an `n`-th root for every `n > 0`.

- `IsChainCocycle inv k c`: `c` is a cocycle, `c(1, 1) = 1` and `inv [c] = 1/k!`.
- `exists_chain_step`: from a chain cocycle `c` at `k`, root extraction applied to
  `x = inv⁻¹(1/(k+1)!)`, which satisfies `(k+1) x = [c]`, followed by normalization, gives a
  chain cocycle `c'` at `k + 1` with `c'^{k+1} = c` exactly.
- `chain k`, defined by recursion from the constant cocycle `1` at `k = 0` and a choice in each
  step, is a sequence `ζ_k` with `inv [ζ_k] = 1/k!` and `ζ_{k+1}^{k+1} = ζ_k`
  (`chain_succ_pow`). By induction, `ζ_l^m = ζ_k` whenever `k ≤ l` and `l! = m · k!`
  (`chain_pow`).
- `degreeCocycle n = ζ_n^{(n-1)!}`. It is a cocycle (`isTwoCocycle_degreeCocycle`) and is
  normalized on both sides (`degreeCocycle_one_left`, `degreeCocycle_one_right`, from the
  Library's `IsTwoCocycle.apply_one_left` and `IsTwoCocycle.apply_one_right`). Its invariant is
  `1/n` for `n > 0` (`inv_unitsClass_degreeCocycle`, since `(n-1)!/n! = 1/n`).
- `degreeCocycle_pow`: `(c_{rn})^r = c_n` for `n, r > 0`. Indeed `(rn - 1)! · r = M · (n - 1)!`
  where `(rn)! = M · n!`, and `ζ_{rn}^M = ζ_n` by `chain_pow`.

Indexing by the degree `n` rather than by open subgroups means only the countable chain `ζ_k` has
to be built. No countability of the open subgroups of `Γ` and no Mittag-Leffler argument is
needed.
