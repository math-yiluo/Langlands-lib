# Existence of Kottwitz's distinguished extension of `Γ` by `𝔻`

`Langlands.Endoscopy.Rigid.distinguishedExtensionExistence` proves
[`DistinguishedExtensionExistenceStatement`](IsocrystalStatement.md) in every universe `u`. Let
`F` be a `p`-adic field (a nonarchimedean local field of characteristic `0`) with separable
closure `K`. Then there is an extension `E : DExtension F K` of `Γ = Gal(K/F)` by `𝔻(K)` with
`E.IsDistinguished (Local.invariant F K)`. That is, `E` has a continuous section `s` of its
projection whose cocycle `ξ(σ, τ) = s(σ) s(τ) s(στ)⁻¹` has level-`N` component of invariant
`1/[Γ : N]` for every open normal subgroup `N`.

The source is T. Kaletha, *Rigid inner forms vs isocrystals*, J. Eur. Math. Soc. 20 (2018),
§3.1, display (3.1), cited from arXiv 1502.00650v2 (source id
`kaletha-rigid-vs-isocrystals-1502-00650-v2`, SHA-256
`067aa7999a96980da07ebf90ab5cf7b30819a34235460c0818ad6d96dae2cfb3`). There the distinguished
class is the image of `1 ∈ ℤ̂ = lim H²(Γ, μ_{[E:F]})` in `H²(Γ, 𝔻)`, and the extension is the
one this class defines. The proof here does not pass through `H²(Γ, 𝔻)`. It writes down a
`𝔻(K)`-valued cocycle with the required level-wise invariants and takes the crossed product.

## What is used about `F`

`exists_isDistinguished` proves the conclusion for any Galois extension `K/F`, any additive
isomorphism `inv : H²(Γ, Kˣ) ≃+ ℚ/ℤ` and any `K` in which every unit has `n`-th roots for all
`n > 0`. For the statement, `inv` is `Local.invariant F K`. The roots exist because `K` is
separably closed (`IsSepClosure.sep_closed`) of characteristic `0`
(`charZero_of_injective_algebraMap`), so `IsSepClosed.exists_pow_nat_eq` applies with `n ≠ 0`
in `K`.

## The cocycle `ξ`

[`DistinguishedCocycles`](DistinguishedCocycles.md) provides normalized locally constant cocycles
`c_n = degreeCocycle inv hdiv n : Γ × Γ → Kˣ` with `inv [c_n] = 1/n` and `(c_{rn})^r = c_n`.

- `dPointsAction`, a local instance, makes `dAction` a distributive action of `Γ` on `𝔻(K)`.
  `smul_val_apply` computes it level-wise.
- `isTopologicalGroup_dPoints`: `𝔻(K)`, with the subspace topology of the product of discrete
  copies of `Kˣ`, is a topological group.
- `continuousSMul_dPoints`: the action is continuous. Each level `(σ, x) ↦ σ(x_N)` is locally
  constant by `isLocallyConstant_smul_units`.
- `dCocycleFun σ τ = (c_{[Γ : N]}(σ, τ))_N` lies in `𝔻(K)`. For `N' ≤ N`,
  `[Γ : N'] = [N : N'] · [Γ : N]` (`Subgroup.relIndex_mul_index`), and both indices are positive
  (`index_ne_zero_of_openNormal`). So `degreeCocycle_pow` gives
  `c_{[Γ:N']}^{[N:N']} = c_{[Γ:N]}`, which is the transition condition of `dSubgroup`.
- `dCocycle` packages it as a `Langlands.NormalizedTwoCocycle`. The cocycle identity holds
  level-wise by `isTwoCocycle_degreeCocycle`, and the value at `(1, 1)` is `1` by
  `degreeCocycle_one_left`.
- `continuous_dCocycle`: every level of `ξ` is locally constant, so `ξ` is continuous into
  `𝔻(K)`.

## The extension

`dExtension` is the crossed product `(dCocycle inv hdiv).Extension` of
`Langlands.GroupTheory.CocycleExtension`. Its points are pairs `(a, σ)` with the product topology,
multiplied by `(a, σ)(b, τ) = (a · σ(b) · ξ(σ, τ), στ)`. The fields of `DExtension` come from that
module:

- the topological group structure from `Extension.topologicalGroup` and `continuous_dCocycle`;
- `incl = inl` and `proj = projection`, with continuity, injectivity, surjectivity and
  `range_inl_eq_ker_projection`;
- the conjugation formula `conj_incl` from `conjugate_inl`, since `projection x = x.right`
  and the action is `dAction`.

The remaining field `isEmbedding_incl` is `isEmbedding_inl`. Composed with the homeomorphism
`homeomorphProd` to `A × G`, `inl` becomes `a ↦ (a, 1)`, an embedding by
`isEmbedding_prodMkLeft`.

## Distinguishedness

`isDistinguished_dExtension` takes `s = sectionMap`, `σ ↦ (1, σ)`, and `ξ = dCocycleFun`. The
section is continuous (`continuous_sectionMap`) and lifts the identity
(`projection_sectionMap`), and `sectionMap_factorSet` gives `s(σ) s(τ) s(στ)⁻¹ = inl (ξ(σ, τ))`.
At level `N`, the component of `ξ` is `c_{[Γ : N]}`. By `hasInvariant_iff`, `unitsClass_of` and
`inv_unitsClass_degreeCocycle`, its invariant is `1/[Γ : N]`.
