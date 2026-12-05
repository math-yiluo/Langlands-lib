# Reducibility of a shifted pair as a relative induction to the whole cover

Setting: `F` is a nonarchimedean local field and `n` a natural number with `(n : F) ≠ 0`,
and every `n`-th root of unity `a` satisfies `a ^ n = 1` (`hA`). The covers are
`G k = (K k).pointwiseMul (determinantTwist H c)` of `GL_k(F)`, for central 2-cocycles `K k`
with values in the `n`-th roots of unity, a pairing `H` and an integer `c`, with splitting
data `D k`; `ε` is a faithful character of the roots of unity. `ρ` is a genuine smooth
representation of `G r` with `0 < r`, and `kpTwoBlockTwistMember K H c D ε ρ t` is its twist
`ρ ν ^ t` by the real power `t` of the absolute value of the determinant.

## The theorem

`kpPairLeviInduction_not_isIrreducible` assumes:

- `s₀` is a reducibility exponent of `ρ` (`IsKPReducibilityExponent`);
- `t, t'` are real numbers with `t' = t + s₀`, and `r + r = s`;
- `m` is a map of extensions from `blockLeviCocycle` of the two-block shape
  `BlockShape.ofPair r r` of `GL_s` to `G s`, over the identity of the coefficients and the
  Levi embedding, and `ω` is a character of the centre of the cover of `GL_s`;
- `A` is a metaplectic tensor product (`IsGenuineMetaplecticTensorProduct`), for `m` and `ω`,
  of the pair `(ρ ν ^ t, ρ ν ^ t')` (`blockPairFamily`) on the covered Levi of that shape;
- `I₂ ⊆ J₂` are root subsets of `GL_s`, with `J₂` the set of all simple roots and standard
  shape of `I₂` equal to `(r, r)`.

The conclusion: the relative induction `kpLeviInduction` from `M̃_{I₂}` to `M̃_{J₂}` of the
pullback of `A` along `kpShapeLeviEquiv` is not irreducible.

## Proof

After substituting `J₂`, `t'` and `s`, the shape `ofPair r r` is definitionally the Library's
`Shahidi.twoBlocks r r` and the pair family is `twoBlocksFamily`. The Library's
`kpTwoBlockShiftedProduct_reducible_iff`, with shift `s₀`, gives that the normalized
induction `kpNormalizedInduction` of `A` to the whole cover is not irreducible. The
comparison `kpNormalizedInductionShapeIso` identifies its pullback along `kpWholeLeviEquiv`
with the relative induction in the conclusion, and irreducibility is invariant under
pullback along a group isomorphism (`CuspidalSupport.isIrreducible_comp_mulEquiv_iff`).

## Origin

The reducibility of the induction of `ρ ν ^ t` and `ρ ν ^ (t + s₀)` is Kaplan, Lapid and Zou
(doi:10.1090/ert/659), Proposition 6.10(2), in the Library's form
`kpTwoBlockShiftedProduct_reducible_iff`. This module restates it as a relative induction
between covered standard Levi subgroups at a rank only propositionally equal to `r + r`, as
needed on the cover of a merged block of a segment. It serves the segment formulas of their
Proposition 7.2.
