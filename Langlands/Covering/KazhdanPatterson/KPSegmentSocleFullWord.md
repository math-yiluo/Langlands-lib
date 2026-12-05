# The normalized uniform Jacquet module of a segment socle

Setting: `F` is a nonarchimedean local field, `[NeZero n]`, `(n : F) ≠ 0`, and every `n`-th
root of unity `a` satisfies `a ^ n = 1` (`hA`). The covers are
`G s = (K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`, for central 2-cocycles `K s`
with values in the `n`-th roots of unity, a pairing `H` and an integer `c`, with splitting data
`D s` and a faithful coefficient character `ε`. `Δ = [a, b]_ρ` is a segment (`KPSegment`) of
these covers with base `ρ` on the cover of `GL_r`; its factors (`Δ.factors`) are
`ρ ν ^ (Δ.exponent (a + i))` for `0 ≤ i < b - a + 1`.

## The theorem

`KPSegment.socle_fullWord` assumes:

- the pairing is skew, `H y x = (H x y)⁻¹`, and its radical `{x | ∀ y, H x y = 1}` is the
  subgroup of `n`-th powers;
- the torus law `G k (diag t, diag v) = torusPairing H c t v` holds for every `k`;
- a comparison `hmap s C` of the block Levi cocycle with `G s` is given for every `s > 0` and
  every block shape `C` of `s`;
- the base `ρ` is irreducible and quasicuspidal (`IsKPQuasicuspidal`), `s₀` is its reducibility
  exponent (`IsKPReducibilityExponent`), and `Δ.exponent = s₀` or `Δ.exponent = -s₀`;
- `ω` is a character of the centre of `G (deg Δ)`, and `Z` is a `Z(Δ)_ω`
  (`IsKPSegmentSocle`).

It concludes that for every comparison `m'` of the block Levi cocycle of the uniform shape
`Δ.shape` with `G (deg Δ)`, the normalized Jacquet module `kpNormalizedJacquet` of `Z` along
`Δ.shape` is a metaplectic tensor product (`IsGenuineMetaplecticTensorProduct`) of `Δ.factors`
for `m'` and `ω`.

## Proof

By `IsKPSegmentSocle`, `Z` is a strong socle of the normalized induction of a metaplectic tensor
product `τ` of `Δ.factors`, for some comparison `m` and the character `ω`. The step is nonzero,
since `s₀ > 0`. `KPSegment.adjacentInduction_not_isIrreducible_signed` shows that every adjacent
relative induction of the pullback of `τ` is not irreducible. Then
`KPSegment.socle_uniformJacquet_nonempty_equiv_of_ne_zero` gives an equivalence of the Jacquet
module of `Z` with `τ`. The Jacquet module is therefore a metaplectic tensor product for `m`
(`IsGenuineMetaplecticTensorProduct.of_iso`), and also for `m'`, since the property does not
depend on the comparison (`isGenuineMetaplecticTensorProduct_iff_of_comparison`).

## Origin

For a step `s₀` this is the full-word formula for `Z(Δ)_ω` of Kaplan, Lapid and Zou,
Proposition 7.2 (doi:10.1090/ert/659). For a step `-s₀` the factors are those of a segment of
step `s₀` in decreasing order; this is the case used for the full-word formula of `L(Δ)_ω`. The
hypotheses on the pairing, the torus law and the block comparisons hold for the covers built
from the Hilbert norm residue pairing in either convention: the Library proves them in the
module `KPFiniteBlockComparisons` (`kpHilbertPairing_skew`, `kpHilbertPairing_radical`,
`kpHilbertFamily_diag`, `kpHilbertFamilyBlockMapData`).
