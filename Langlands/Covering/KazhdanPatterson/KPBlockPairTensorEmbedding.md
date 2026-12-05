# A two-block metaplectic tensor embedded in a uniform metaplectic tensor

## Twisting by a character trivial on the determinant-power subgroup

Setting (section `LeviTwist`): `F` is a nonarchimedean local field, `A` a commutative
coefficient group, `σ` a central 2-cocycle on `GL_r(F)` with values in `A`, `B` a block shape,
`e` an exponent with `(e : F) ≠ 0` and `a ^ e = 1` for all `a ∈ A`, with splitting data `D`,
block cocycles `κ`, a pairing `H`, an integer `c`, a comparison `m`, block splitting data `Dᵢ`,
`0 < B.length`, and genuine block representations `π i`.

- `coveredLeviPowerTwist B e σ he D ε χ hχ`: for a character `χ` of the covered Levi
  `leviPreimage B σ` that is trivial on the determinant-power subgroup
  `coveredLeviPowerSubgroup B e σ`, the twist functor on genuine smooth representations
  (`GenuineSmoothRep.twistFunctor`). The kernel of `χ` contains an open subgroup and the
  coefficients, so the twist is smooth and genuine.
- `IsGenuineMetaplecticTensorProduct.leviPowerTwist`: if `τ` is a metaplectic tensor product
  of the `π i` with central character `ω`, and `χ(z) ω(z) = ω'(z)` on the centre of the cover,
  then the twist of `τ` by `χ` is a metaplectic tensor product of the same `π i` with central
  character `ω'`. Irreducibility is invariant under twisting. The witnessing map from the
  power tensor is unchanged, because `χ` is trivial on the determinant-power subgroup.

## The embedding

Setting: the Kazhdan–Patterson covers `G k = (K k).pointwiseMul (determinantTwist H c)` of
`GL_k(F)` with coefficients the `n`-th roots of unity (`[NeZero n]`, `(n : F) ≠ 0`, `hA`),
splitting data `D k` and a faithful coefficient character `ε`. `B` is the uniform shape
`(r, …, r)` of `GL_{tr}`, `B₂` the shape `ofPair r r` of `GL_s` (`r + r = s`), and `m`, `m₂`
are comparisons for them, as in `KPBlockPairPowerTensor`.

`exists_blockPairTensor_embedding` assumes:

- the pairing is skew (`H y x = (H x y)⁻¹`), its radical is the subgroup of `n`-th powers, and
  every `G k` satisfies the torus law `G k (diag t, diag v) = torusPairing H c t v`;
- `τ` is a metaplectic tensor product of the `π i` on the covered Levi of `B`, with central
  character `ω`;
- `a ≠ b` are blocks with `π a` and `π b` irreducible;
- `ι` and the block-inclusion conditions `hι₀`, `hι₁` are as in
  `exists_blockPairPowerTensor_intertwining`.

It concludes that there are a character `ω₂` of the centre of `G s` and a metaplectic tensor
product `Y` of the pair `(π a, π b)` (`blockPairFamily`) on the covered Levi of `B₂`, for `m₂`
and `ω₂`, with an injective linear map `h : Y → τ` satisfying `h (Y(g) v) = τ(ι g) (h v)`.

## Proof

- The Library's `exists_isGenuineMetaplecticTensorProduct_some_centralCharacter` gives a
  tensor product `Y₀` of the pair for some central character `ω₀`.
- `exists_blockPairPowerTensor_intertwining` gives a nonzero map from the power tensor of the
  pair into `τ ∘ ι` restricted to the determinant-power subgroup.
- Both `Y₀` and `τ ∘ ι` thus receive nonzero maps from this power tensor. The Library's
  finite-index transfer `Clifford.exists_intertwining_comp_subtype` then gives a nonzero
  intertwiner between their restrictions to the determinant-power subgroup. It is used with
  the irreducibility of the external tensor (`isIrreducible_blockCoverExternal`) and the
  conjugation formula `coveredLeviBlockPowerTensor_conj`.
- Commutators lie in the determinant-power subgroup
  (`commutatorElement_mem_coveredLeviPowerSubgroup`). So
  `Clifford.exists_twist_intertwining_of_finiteIndex` gives a character `χ`, trivial on that
  subgroup, and a nonzero intertwiner `tw` from `Y₀` to the twist of `τ ∘ ι` by `χ`.
- `Y` is the twist of `Y₀` by `χ⁻¹`. By `leviPowerTwist` it is a tensor product of the pair for
  `ω₂ = χ⁻¹ ω₀`.
- The map `h` is the linear map of `tw`. It intertwines `Y` with `τ ∘ ι`. It is nonzero, so it
  is injective because `Y` is irreducible (`Representation.IsIrreducible.injective_or_eq_zero`).

## Origin

The construction is an internal step, not a statement of Kaplan, Lapid and Zou
(doi:10.1090/ert/659). The metaplectic tensor products and their characterization by the
determinant-power subgroup are those of their §4.2. It realizes the two-cuspidal product of
their Proposition 6.10(2) inside a segment tensor, as used for the segment formulas of their
Proposition 7.2. The twisting and transfer arguments are Clifford theory for a normal
subgroup of finite index with abelian quotient.
