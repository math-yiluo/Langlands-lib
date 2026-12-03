# The relative truncation for the full parabolic is Arthur's truncation

Module `Langlands.Global.ArthurRelativeTruncationFull`, namespace
`Langlands.Global.ArthurTruncation`. It proves two lemmas:

- `tsum_relativeCosets_full`: for the full set of simple relative roots `JP = Δ_0`, a left
  `G(F)`-invariant `φ` and `S ⊆ Δ_0`, the summand of `Λ^{T,G}` for `S` (a sum over
  `Q_S(F) \ P_{Δ_0}(F)`) equals the summand of `Λ^T` for `S` (a sum over `Q_S(F) \ G(F)`).
- `relativeTruncation_simpleFinset`: for a left `G(F)`-invariant `φ`,
  `relativeTruncation … (simpleFinset ν hG hi) T φ = truncation … T φ`, that is,
  `Λ^{T,G} φ = Λ^T φ`.

Here `Q_S` is the standard parabolic subgroup with `Δ_0^{Q_S} = S`, `Λ^T` is
`ArthurTruncation.truncation` and `Λ^{T,P}` is `ArthurTruncation.relativeTruncation`, both of the
module `Langlands.Global.ArthurTruncation`. The data are those of the truncation operators: a
connected reductive `G` over a number field `F`, a maximal split torus `i` with generic
cocharacter `ν`, reflection data `D`, a subgroup `K` of `G(𝔸)` that is Iwasawa for the minimal
standard parabolic (`hK`), and the bijectivity `hρ` of the restriction of characters of the
minimal standard parabolic to the torus.

## Source

J. Arthur, *An introduction to the trace formula* (2005), in the volume registered as
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura` (PDF page = printed page + 12), §13:
the truncation operator `Λ^T` is defined by (13.1), printed p. 68, as
`∑_P (−1)^{dim(A_P/A_G)} ∑_{δ ∈ P(F) \ G(F)} ∫ φ(nδx) τ̂_P(H_P(δx) − T) dn`, and the partial
truncation operator `Λ^{T,P_1}` on printed p. 73 by the same formula with the standard parabolic
subgroups `Q ⊆ P_1`, the sign `(−1)^{dim(A_Q/A_{P_1})}`, the cosets `Q(F) \ P_1(F)` and the
function `τ̂_Q^{P_1}`. For `P_1 = G` the second formula is the first. On paper this is a
comparison of the two displays. The Lean proof has to identify two index types, the cosets
`Q_S(F) \ P_{Δ_0}(F)` of a subgroup of `P_{Δ_0}(F)` and the cosets `Q_S(F) \ G(F)`, and to
compare the chosen representatives.

## Proof

**The inner sums.** `tsum_relativeCosets_full` substitutes `JP = Δ_0`. The rational points of the
full parabolic are all of `G(F)` (`parabolicRationalSubgroup_full_eq_top`, module
`Langlands.Global.ArthurTruncationCuspidal`). This gives an equivalence `P_{Δ_0}(F) ≃ G(F)` and,
by `Quotient.congr`, an equivalence `E` between the relative cosets `Q_S(F) \ P_{Δ_0}(F)`
(`RelativeCosets`) and the cosets `Q_S(F) \ G(F)` (`ParabolicRationalCosets`). The summand
`g : y ↦ φ_S(y) · τ̂_S(H_0(y) − T)`, with `φ_S` the constant term of `φ` along `Q_S`, is left
`Q_S(F)`-invariant (`Idempotence.truncationKernel_parabolicRational_mul`, module
`Langlands.Global.ArthurTruncationFixedPoint`, which uses the left `G(F)`-invariance of `φ`). For
a relative coset `c`, the chosen representatives of `c` and of `E c` lie in the same coset of
`Q_S(F)` in `G(F)`, so they differ by a left factor in `Q_S(F)` and `g` takes the same value at
both, after multiplying on the right by `x`. Reindexing the unconditional sum by `E`
(`Equiv.tsum_eq`) proves the equality. No summability is needed: the two sums agree term by term
under a bijection of the index types.

**The operators.** Both `Λ^{T,G}` and `Λ^T` are sums over the subsets `S ⊆ Δ_0` with the same sign
`(−1)^{|Δ_0| − |S|}`: the first over the subsets of `simpleFinset ν hG hi`, with the inner sum over
`RelativeCosets S (simpleFinset ν hG hi)`, the second with the inner sum over
`ParabolicRationalCosets`. `relativeTruncation_simpleFinset` unfolds both definitions, identifies
`simpleFinset ν hG hi` with `simpleRelativeRoots i ν` as sets (`mem_simpleFinset`) and applies
`tsum_relativeCosets_full` to each `S`.

## Use

The lemma identifies the term `Q = P = G` wherever a statement about relative truncations is
specialised to the full parabolic: Lapid's formula (11) on `G` as the case `Q = G` of the formula
for the Levi subgroups, and the term `Q = G` of the alternating sum of Lapid's Lemma 5 (1).
