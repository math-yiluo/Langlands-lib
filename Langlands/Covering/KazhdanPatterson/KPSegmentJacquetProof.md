# Proof of the Jacquet module formulas of `Z(Δ)_ω` and `L(Δ)_ω`

This module proves `kpSegmentJacquet : KPSegmentJacquetStatement`, the Jacquet module formulas
of Kaplan, Lapid and Zou, Proposition 7.2 (doi:10.1090/ert/659), as stated in the module
`KPSegmentJacquetStatement`: the full-word formulas for `Z(Δ)_ω` and `L(Δ)_ω` along the uniform
shape, the vanishing along two-block shapes whose first block size is not divisible by the base
rank, and the formulas at the divisible cuts.

## Setting

As in the statement: `F` is a nonarchimedean local field, `[NeZero n]`, `hζ` gives a primitive
`n`-th root of unity in `F`, `(n : F) ≠ 0` (`hn`), every `n`-th root of unity `a` satisfies
`a ^ n = 1` (`hA`), and the pairing `H` is the Hilbert norm residue pairing
`KTheory.hilbertNormResiduePairing hζ` or its inverse (`hH`). For each `s`, `hc s` is the
centrality of the kernel of the Steinberg projection and `ψ s` satisfies
`ψ s (typeASteinbergDefect α x y) = H⁻¹ x y` (`hψ`). The covers are
`G s = (K s).pointwiseMul (determinantTwist H c)` with
`K s = steinbergKPCocycle (hc s) (ψ s) n hn hA H 0`, with splitting data `D s` and a faithful
coefficient character `ε`. `Δ = [a, b]_ρ` is a segment with `k = b - a + 1` positions whose base
`ρ`, on the cover of `GL_{r₀}`, is irreducible and quasicuspidal (`hbase`, `hquasi`), and whose
step `Δ.exponent` is the reducibility exponent of `ρ` (`hexpo`).

## The head as a socle of the reversed segment

`KPSegment.reverse_isKPSegmentSocle_of_kpHead` assumes the setting above (with `hζ`, `hH`, `hc`,
`ψ`, `hψ`, `hbase`, `hquasi` and `hexpo` for `Δ`), a character `ω` of the centre of
`G (deg Δ)` and an `L(Δ)_ω` called `L` (`IsKPSegmentHead`). It concludes that `L` is a
`Z(Δ.reverse)_ω` (`IsKPSegmentSocle`), where `Δ.reverse` is the reversed segment of the module
`KPSegmentReverse` (same base and rank, step `-Δ.exponent`, start `-b`, `k` positions). Proof:
`KPSegment.reverse_isKPSegmentSocle_of_head` with its socle-head hypothesis supplied by
`kpSegmentSocleHead` (the proof of `KPSegmentSocleHeadStatement`): for every comparison and
every pair of metaplectic tensor products of `Δ.factors` and `Δ.factorsDown`, some irreducible
representation is a strong head of the first induction and a strong socle of the second.

## Proof of `kpSegmentJacquet`

The proof first collects the inputs for the Hilbert-symbol covers from the module
`KPFiniteBlockComparisons`: the pairing is skew (`kpHilbertPairing_skew`), its radical is the
subgroup of `n`-th powers (`kpHilbertPairing_radical`), the covers have the torus law
(`kpHilbertFamily_diag`), and every block shape of positive degree has the comparison
`kpHilbertFamilyBlockMapData`, whose cochain is `1` by definition. The five clauses are then:

1. The full word of `Z(Δ)_ω`: `KPSegment.socle_fullWord` (module `KPSegmentSocleFullWord`)
   with the reducibility exponent `s₀ = Δ.exponent` and the sign case `Δ.exponent = s₀`.
2. The full word of `L(Δ)_ω`: by the helper above `L` is a `Z(Δ.reverse)_ω`. The reversed
   segment has the base and rank of `Δ`, so `hbase`, `hquasi` and `hexpo` apply to it, and its
   step is `-s₀`. `KPSegment.socle_fullWord` for `Δ.reverse` with the sign case `-s₀` gives a
   tensor product of `Δ.reverse.factors`, which is `Δ.factorsDown` by
   `KPSegment.reverse_factors`.
3. The cuts not divisible by `r₀`: `kpSegmentJacquet_subsingleton_of_not_dvd` (module
   `KPSegmentNondivisibleJacquet`).
4. The divisible cut of `Z(Δ)_ω` at `0 < q < k`: `KPSegment.split_jacquet_tensor` (module
   `KPSegmentSplitJacquet`) for `Δ` with `l₁ = q`, `l₂ = k - q` and the starts `a` and `a + q`.
   With these parameters the two subsegments `Δ.reposition a q` and
   `Δ.reposition (a + q) (k - q)` are by definition `Δ.initial q` and `Δ.terminal q`, and the
   split shape is `Δ.initialSplitShape q`, so the theorem is the clause.
5. The divisible cut of `L(Δ)_ω` at `0 < q < k`: `KPSegment.split_jacquet_tensor` for the
   reversed segment `Δ.reverse = [-b, -a]` with the step `-s₀`, `l₁ = k - q`, `l₂ = q`, and the
   starts of `(Δ.terminal q).reverse` and `(Δ.initial q).reverse`, which are `-b`, the start of
   `Δ.reverse`, and `-b + (k - q)` (checked by `omega`). The subsegments of `Δ.reverse` are then
   by definition `(Δ.terminal q).reverse` and `(Δ.initial q).reverse`, and the split shape is
   `Δ.terminalSplitShape q`. The helper turns `L`, an `L(Δ_ter)_{ω₁}` called `L₁` and an
   `L(Δ_ini)_{ω₂}` called `L₂` into socles `Z` of `Δ.reverse`, `(Δ.terminal q).reverse` and
   `(Δ.initial q).reverse`, so the theorem gives the tensor product of `(L₁, L₂)` for every
   comparison.

The proof uses `maxHeartbeats 8000000` for the elaboration of the final applications.

## Origin

Kaplan, Lapid and Zou, *Classification of irreducible representations of metaplectic covers of
the general linear group over a non-archimedean local field*, Represent. Theory 27 (2023),
Proposition 7.2, p. 1082 (doi:10.1090/ert/659). In the Lean proof the head `L(Δ)_ω` is
treated as the socle of the reversed segment, and the divisible cuts are computed through the
relative induction of a refined metaplectic tensor product (module `KPSegmentSplitJacquet`).
