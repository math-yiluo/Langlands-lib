# Reducibility of the adjacent relative inductions of a segment tensor, for a step of either sign

The module `KPSegmentAdjacentReducibility` proves
`KPSegment.adjacentInduction_not_isIrreducible` for a segment whose step is the reducibility
exponent `s₀` of its base. This module proves the same conclusion when the step is `s₀` or
`-s₀`, with the same proof and two changes. When the exponents of two adjacent members differ
by `-s₀`, the two-block reducibility criterion is applied at `-s₀`. When the step is negative,
the geometric eigenvalues come from a scalar of absolute value above one.

## The pair induction

Setting (section `PairLevi`): `F` is a nonarchimedean local field and `n` a natural number with
`(n : F) ≠ 0`, and every `n`-th root of unity `a` satisfies `a ^ n = 1` (`hA`). The covers are
`G k = (K k).pointwiseMul (determinantTwist H c)` of `GL_k(F)`, for central 2-cocycles `K k`
with values in the `n`-th roots of unity, a pairing `H` and an integer `c`, with splitting data
`D k`; `ε` is a faithful character of the roots of unity. `ρ` is a genuine smooth
representation of `G r` with `0 < r`, and `kpTwoBlockTwistMember K H c D ε ρ t` is its twist
`ρ ν ^ t`.

`kpPairLeviInduction_not_isIrreducible_of_sub` assumes:

- `s₀` is a reducibility exponent of `ρ` (`IsKPReducibilityExponent`);
- `t, t'` are real numbers with `t' = t - s₀`, and `r + r = s`;
- `m` is a map of extensions from `blockLeviCocycle` of the two-block shape
  `BlockShape.ofPair r r` of `GL_s` to `G s`, over the identity of the coefficients and the
  Levi embedding, and `ω` is a character of the centre of the cover of `GL_s`;
- `A` is a metaplectic tensor product (`IsGenuineMetaplecticTensorProduct`), for `m` and `ω`,
  of the pair `(ρ ν ^ t, ρ ν ^ t')` (`blockPairFamily`) on the covered Levi of that shape;
- `I₂ ⊆ J₂` are root subsets of `GL_s`, with `J₂` the set of all simple roots and standard
  shape of `I₂` equal to `(r, r)`.

The conclusion: the relative induction `kpLeviInduction` from `M̃_{I₂}` to `M̃_{J₂}` of the
pullback of `A` along `kpShapeLeviEquiv` is not irreducible. The proof is that of the Library's
`kpPairLeviInduction_not_isIrreducible` (the case `t' = t + s₀`), with the criterion
`kpTwoBlockShiftedProduct_reducible_iff` applied at the shift `-s₀`.

`kpPairLeviInduction_not_isIrreducible_signed` has the same hypotheses with
`t' = t + s₀ ∨ t' = t - s₀`. It is the case distinction between the two results.

## A scalar on the coinvariants of a pair induction

Setting (section `PairInduction`): as above, with the covers indexed by `s`.

`exists_pairInduction_coinvariant_scalar_signed` assumes:

- `ρ` is a genuine representation of the cover of `GL_r(F)`; it is quasicuspidal, and `s₀` is
  its reducibility exponent;
- `x' = x + s₀` or `x' = x - s₀`, and `r + r = s`;
- `Y` is a metaplectic tensor product, for a comparison `m₂` and a central character `ω₂`, of
  `(ρ ν ^ x, ρ ν ^ x')` (`kpTwoBlockTwistMember`) on the covered Levi of `ofPair r r`;
- the lifted block scalar powers `coveredLeviBlockScalarPower … n i a` of the two blocks act on
  `Y` by the values `zs i` of an injective function `zs`;
- `z'` is an element of the whole cover of `GL_s` (the standard Levi of `Finset.univ`) equal to
  the lifted scalar power of block `0`, and `I₂` has shape `ofPair r r`.

It concludes that some nonzero invariant subspace `V` of the relative induction
`kpLeviInduction` of the pullback of `Y` to `M̃_{I₂}` (along `kpShapeLeviEquiv`) carries a scalar
`c'`: for every `w ∈ V`, `z' w - c' w` lies in the relations of the `Ũ_{I₂}`-coinvariants. The
proof is that of the Library's `exists_pairInduction_coinvariant_scalar`, with the reducibility
from `kpPairLeviInduction_not_isIrreducible_signed`.

## The main theorem

Setting (section `Segment`): `F` is a nonarchimedean local field, `[NeZero n]`, `(n : F) ≠ 0`,
and `hA` holds. The covers are `G s = (K s).pointwiseMul (determinantTwist H c)`, with splitting
data `D s` and a faithful coefficient character `ε`. `Δ` is a segment (`KPSegment`) with base
`ρ` on the cover of `GL_r`, step `Δ.exponent`, start `a` and `b - a + 1` positions; its factors
are `ρ ν ^ (Δ.exponent (a + i))`.

`KPSegment.adjacentInduction_not_isIrreducible_signed` assumes:

- the pairing is skew, `H y x = (H x y)⁻¹`, and its radical `{x | ∀ y, H x y = 1}` is the
  subgroup of `n`-th powers;
- the torus law `G k (diag t, diag v) = torusPairing H c t v` holds for every `k`;
- a comparison `hmap s C` of the block Levi cocycle with `G s` is given for every `s > 0` and
  every block shape `C` of `s`;
- the base `ρ` is irreducible and quasicuspidal, `s₀` is its reducibility exponent
  (`IsKPReducibilityExponent`, which includes `s₀ > 0`), and `Δ.exponent = s₀` or
  `Δ.exponent = -s₀`;
- `τ` is a metaplectic tensor product of the factors of `Δ`, for a comparison `m` and a central
  character `ω`, on the covered Levi of `Δ.shape`;
- `k + 1 < b - a + 1`.

It concludes that the relative induction `kpLeviInduction`, from the uniform covered standard
Levi to the covered standard Levi of `Δ.shape.adjacentMerge k`, of the pullback of `τ` along
`kpShapeLeviEquiv` is not irreducible.

## Proof

The proof is that of `KPSegment.adjacentInduction_not_isIrreducible`, step by step, with two
changes:

- The step is nonzero, since `s₀ > 0`. `KPSegment.exists_geometric_scalarPower_eigenvalues_of_ne_zero`
  gives a scalar `a ∈ Fˣ`, a nonzero `α` and a real `0 < β < 1` such that the lifted scalar
  power of `a` acts on member `i` by `α β ^ i`. As before, the lifted block scalar powers act
  on `τ` by `α β ^ i` and on the pair tensor `Y` of the members `k`, `k + 1` by the distinct
  values `α β ^ k`, `α β ^ (k + 1)`.
- The exponents `x = Δ.exponent (a + k)` and `x' = Δ.exponent (a + k + 1)` of these members
  satisfy `x' = x + s₀` when the step is `s₀` and `x' = x - s₀` when it is `-s₀`.
  `exists_pairInduction_coinvariant_scalar_signed` gives the nonzero invariant subspace and the
  scalar.

The rest is unchanged: the embedding of `Y` into `τ` (`exists_blockPairTensor_embedding`), the
central element of the uniform covered standard Levi acting on `τ` and on the transposed word
by distinct scalars, and the Library's `kpAdjacentInduction_not_isIrreducible_of_mergedBlock`.

## Origin

The reducibility is the case of two adjacent members in the proof of the segment formulas of
Kaplan, Lapid and Zou, Proposition 7.2 (doi:10.1090/ert/659). A segment of step `-s₀` lists the
members of a segment of step `s₀` in decreasing order, so its adjacent members are `ρ ν ^ x`
and `ρ ν ^ (x - s₀)`. The input is the reducibility of the two-cuspidal product of their
Proposition 6.10(2), for a single genuine cuspidal `ρ` and `ρ ν ^ {±s_ρ}`. It is transported
into the segment tensor by the block inclusion and the metaplectic tensor products of their
§4.2. The argument through central scalars on Jacquet modules is internal to the Library.
