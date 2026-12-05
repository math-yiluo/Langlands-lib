# The reversed segment and the full-word formula of a segment head

## The reversed segment

For covers `σ r` of `GL_r(F)` with splitting data `D r` and a faithful coefficient character `ε`,
let `Δ = [a, b]_ρ` be a segment (`KPSegment`) with base `ρ`, step `s` (`Δ.exponent`, so that
`ν_ρ = ν ^ s`), start `a` and `b - a + 1` positions (`Δ.length`). Its member at the position
`i` (`KPSegment.member`) is `ρ ν ^ (s (a + i))`.

- `KPSegment.reverse` is the segment with the same rank and base, the step `-s`, the start
  `-b = -(a + (b - a + 1) - 1)` and the same number of positions.
- `KPSegment.reverse_member`: for `i < b - a + 1`, the member of `Δ.reverse` at the position `i`
  is the member of `Δ` at the position `b - a - i`, since `(-s)(-b + i) = s (b - i)`.
- `KPSegment.reverse_factors`: the family `Δ.reverse.factors` equals the decreasing family
  `Δ.factorsDown = (ρ ν_ρ ^ b, …, ρ ν_ρ ^ a)` of `Δ`. Both are indexed by the uniform shape,
  which `Δ.reverse` shares with `Δ`.

## The head as a socle of the reversed segment

The rest of the file works with the covers `G s = (K s).pointwiseMul (determinantTwist H c)` of
`GL_s(F)`, for central 2-cocycles `K s` with values in the `n`-th roots of unity, a pairing `H`
and an integer `c`, where `F` is a nonarchimedean local field, `(n : F) ≠ 0`, every `n`-th root
of unity `a` satisfies `a ^ n = 1` (`hA`), `D s` are splitting data and `ε` is a faithful
coefficient character. `ω` is a character of the centre of `G (deg Δ)`.

`KPSegment.reverse_isKPSegmentSocle_of_head` assumes the socle-head comparison `hhead`: for every
comparison `m` of the block Levi cocycle of the uniform shape with `G (deg Δ)`, every character
`ω`, and metaplectic tensor products `τ` of `Δ.factors` and `τ'` of `Δ.factorsDown` (for `m`
and `ω`), some irreducible representation is both a strong head (`IsIrreducibleHead`) of the
normalized induction of `τ` and a strong socle (`IsIrreducibleSocle`) of the normalized
induction of `τ'`. Under `hhead`, every `L(Δ)_ω` (`IsKPSegmentHead`) is a `Z(Δ.reverse)_ω`
(`IsKPSegmentSocle`).

Proof: `L` is a strong head of the induction of a tensor product `τ` of `Δ.factors` for some
comparison `m`. The module `KPSegmentReverseTensor` supplies a tensor product `τ'` of
`Δ.factorsDown` for the same `m` and `ω`
(`IsGenuineMetaplecticTensorProduct.exists_segment_factorsDown`). By `hhead`, some `L'` is a
strong head of the induction of `τ` and a strong socle of the induction of `τ'`. Two strong
heads of one representation are equivalent (`IsIrreducibleHead.nonempty_headEquiv`), so `L` is a
strong socle of the induction of `τ'` (`IsIrreducibleSocle.of_targetEquiv`), and `τ'` is a
tensor product of `Δ.reverse.factors` by `KPSegment.reverse_factors`.

The hypothesis `hhead` is the head part of the conclusion of the statement
`KPSegmentSocleHeadStatement` (the first part of Kaplan, Lapid and Zou, Proposition 7.2,
doi:10.1090/ert/659), without its multiplicity-one part.

## The full-word formula of the head

`KPSegment.head_fullWord` assumes `[NeZero n]`, `hhead` as above, and:

- the pairing is skew, `H y x = (H x y)⁻¹`, and its radical `{x | ∀ y, H x y = 1}` is the
  subgroup of `n`-th powers;
- the torus law `G k (diag t, diag v) = torusPairing H c t v` holds for every `k`;
- a comparison `hmap s C` of the block Levi cocycle with `G s` is given for every `s > 0` and
  every block shape `C` of `s`;
- the base `ρ` is irreducible and quasicuspidal (`IsKPQuasicuspidal`), and the step of `Δ` is
  its reducibility exponent (`IsKPReducibilityExponent`);
- `L` is an `L(Δ)_ω` (`IsKPSegmentHead`).

It concludes that for every comparison `m'` of the block Levi cocycle of the uniform shape with
`G (deg Δ)`, the normalized Jacquet module `kpNormalizedJacquet` of `L` along the uniform shape
is a metaplectic tensor product (`IsGenuineMetaplecticTensorProduct`) of the decreasing family
`Δ.factorsDown` for `m'` and `ω`.

Proof: `L` is a `Z(Δ.reverse)_ω` by `KPSegment.reverse_isKPSegmentSocle_of_head`. The reversed
segment has the same base, of the same rank, and the step `-s₀`, where `s₀` is the step of `Δ`.
`KPSegment.socle_fullWord` (module `KPSegmentSocleFullWord`), applied to `Δ.reverse` with the
reducibility exponent `s₀` and the sign case `-s₀`, gives that the Jacquet module is a tensor
product of `Δ.reverse.factors`, which is `Δ.factorsDown`.

## Origin

This is the full-word formula for `L(Δ)_ω` of Kaplan, Lapid and Zou, Proposition 7.2
(doi:10.1090/ert/659): the normalized Jacquet module of `L(Δ)_ω` along the uniform Levi is the
metaplectic tensor product of `ρ ν_ρ ^ b, …, ρ ν_ρ ^ a` for `ω`. The reversed segment is an
internal device: a segment of step `-s₀` lists the members of a segment of step `s₀` in
decreasing order, so that the head of the increasing induction is handled as the socle of the
decreasing one.
