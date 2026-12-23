# Tadić rectangles in the labels of a mixed Arthur row and of its swap

This module computes the ordinary GL labels in the mixed construction of
AGIKMS, Proposition 4.5.2, on both sides of the swap of the two `SL₂` factors.
Take a family of A-parameters `X j` of the Weil group of `E`, where every member
except one index `k` is tempered and `X k` has the shape `φ₀ ⊠ S₂`. Then the summed
labels of the family and of the swapped family are sums of Tadić multisegments
`a(B_i, A_i)^(ρ_i)` and `a(A_i, B_i)^(ρ_i)` with the same unitary cuspidal data
`ρ_i`. The main results are `rowLabels_isTadicTransposePair` and its indexed form
`rowLabels_tadic`, both in `Langlands.Endoscopy.CoTempered.MixedOperators`.

## Rectangles and transposed pairs

`tadicMultisegment ρ n d hd` (module `TadicMultisegments`) is Tadić's `a(n,d)^ρ`:
the `n` segments `ν^(j-(n-1)/2) Δ[d]^ρ` for `0 ≤ j < n`. A `TadicRectangle T`
records a unitary cuspidal datum `base`, a positive `count` `n` and a positive
`length` `d`. Its `multisegment` is `a(n,d)^ρ`. Its `transpose` exchanges `n` and
`d` and so has multisegment `a(d,n)^ρ`.

`IsTadicTransposePair M M'` says that one finite multiset `L` of rectangles gives
`M` as the sum of the multisegments of `L` and `M'` as the sum of the multisegments
of the transposed rectangles. It holds for one rectangle (`single`) and for `0`
(`zero`), and it is closed under sums of two pairs (`add`) and of finitely many
pairs (`sum`). `exists_fin` lists `L` as `Fin r → TadicRectangle`, so the pair is
`∑ i, a(B_i, A_i)^(ρ_i)` and `∑ i, a(A_i, B_i)^(ρ_i)` with `A_i, B_i > 0` and each
`ρ_i` unitary.

Three facts about segments are used:

- `tadicMultisegment_one`: `a(1,d)^ρ` is the single centered segment `Δ[d]^ρ`,
  by unfolding.
- `sum_twist_eq_tadicMultisegment`: let `Γ` have length `d` and base
  `ρ ν^(-(n-1)/2 - (d-1)/2 - x)`. Then the `n` twists `ν^(j+x) Γ`, `0 ≤ j < n`,
  sum to `a(n,d)^ρ`. The proof compares the two maps on `Multiset.range n` term by
  term with `CuspidalDatum.twist_twist`.
- `SpehPair.exists_unitary_of_hasCenter_zero`: a segment with center `0` is
  `Δ[d]^ρ` for its length `d` and a unitary `ρ`. This is the case `x = 0` of
  `SpehPair.exists_unitary_of_hasCenter`.

## Traces of the special blocks

`BlockLift.symmetricTrace_diag2` evaluates the character of `Sym^(d-1)` at
`diag(s, s⁻¹)` as `∑_{j<d} s^(d-1-2j)`. `symmetricTrace_one` says the trivial
representation has trace `1`. `symmetricTrace_two_inv` says the standard
representation has trace `tr b` at `b⁻¹`, since `b⁻¹ = adj b` for `b ∈ SL₂`.

`ArtinBlock.withSpecial X m` is the block `σ ⊗ Sp(m+1)` on the Weil
representation `σ` of `X`. `trace_withSpecial_zero` gives the trace `tr σ(w)` of
`σ ⊗ Sp(1)` at `(w,b)`. `trace_withSpecial_one` gives the trace
`tr σ(w) · |w|^(1/2) · tr b` of `σ ⊗ Sp(2)`. `ArtinBlock.trace_diagonal` evaluates
a block `σ ⊗ Sp(m+1)` at the Artin diagonal `(w, diag(|w|^(1/2), |w|^(-1/2)))`:
there its trace is that of the uncentered string `σ ⊕ σν ⊕ … ⊕ σν^m`, namely
`tr σ(w) · ∑_{j=0}^m |w|^j`. The trace formula of a block evaluates `Sym^m` at
`b⁻¹`. The inverse of the Artin diagonal is `diag(|w|^(-1/2), |w|^(1/2))` (private
`diagonal_inv`), so the result follows from `symmetricTrace_diag2` and the private
identity `|w|^(m/2) · |w|^(-(m-2j)/2) = |w|^j`.
`seg_withSpecial_base` says that replacing the special part of a block does not
change the base of its segment. `seg_length` says that the segment of
`σ ⊗ Sp(m+1)` has length `m+1`.

## Labels

`artinLabel_sum_fintype` is the additivity `artinLabel_sum` of labels, stated for
an arbitrary finite index type through `Fintype.equivFin`.
`artinLabel_twist_block` combines `artinLabel_twist` with `ArtinBlock.label`.
For a supercuspidal correspondence it gives the label `{ν^s Δ}` of the twist of a
block by `|·|^s`, where `Δ` is the segment of the block.

This lemma and all the lemmas after it assume that the supercuspidal map `c₀` is a
supercuspidal correspondence (hypothesis `h₀ : IsSupercuspidalCorrespondence _ c₀`).
`ArtinBlock.center` and `rowLabel_center` also use this hypothesis.

`rowLabel_tempered`: let `A` be a tempered A-parameter of positive rank, so its
Arthur `SL₂` acts trivially. `BlockDecomposition.exists_decomposition` writes its
associated Artin representation as a sum of blocks `σ_i ⊗ Sp(m_i+1)`, so the label
of `A` is the sum of the block segments `Δ_i` (`ArtinBlock.label`). The Weil image
is bounded, so each `Δ_i` has center `0` (`ArtinBlock.center`). Hence
`Δ_i = Δ[m_i+1]^(ρ_i)` with `ρ_i` unitary, which is `a(1, m_i+1)^(ρ_i)`. The swap
`swapRep A` moves `Sp(m_i+1)` to the Arthur `SL₂`. At `(w,b)` its associated Artin
representation has the trace of `A` at the Artin diagonal, by `tempered_eval`
and `trace_diagonal`. That trace is the trace of the sum over `i` and `0 ≤ j ≤ m_i`
of the twists `|·|^j (σ_i ⊗ Sp(1))`. Additivity and `artinLabel_twist_block` give
the label `∑_i ∑_j {ν^j Γ_i}`, where `Γ_i` is the one-point segment on the base
`ρ_i ν^(-m_i/2)` of `Δ_i`. By `sum_twist_eq_tadicMultisegment` with `x = 0` this
is `∑_i a(m_i+1, 1)^(ρ_i)`.

`rowLabel_shape`: let `A` have `Shape A`, so its trace is that of `φ₀ ⊠ S₂` with
`φ₀` tempered and irreducible. `Shape.baseBlock` gives a single block
`σ ⊗ Sp(m+1)` for `φ₀`, whose segment `Δ` is the label of `φ₀`. By
`rowLabel_center`, `Δ` has center `0`, so `Δ = Δ[m+1]^ρ` with `ρ` unitary.
`Shape.rowLabel_source` gives the label `spehSegmentMultisegment Δ 2` of `A`, and
`spehSegments_multiset` identifies it with `a(2, m+1)^ρ`. For the swap,
`trace_diagonal` and `trace_withSpecial_one` give the trace of the associated Artin
representation of `swapRep A`. It is the trace of the sum over `0 ≤ j ≤ m` of the
twists `|·|^(j - 1/2) (σ ⊗ Sp(2))`, since `|w|^(j-1/2) · |w|^(1/2) = |w|^j`. Its
label is `∑_j {ν^(j-1/2) Γ}` with `Γ` the length-2 segment on the base `ρ ν^(-m/2)`.
By `sum_twist_eq_tadicMultisegment` with `x = -1/2` this is `a(m+1, 2)^ρ`.

In both lemmas the label of `A` is the multisegment of one family of rectangles and
the label of `swapRep A` is that of the transposed family.

`rowLabels_isTadicTransposePair`: let `c₀` be a supercuspidal correspondence and
let `X : ∀ j : Fin n, ARep … (d j)` have positive ranks, with `X j` tempered for `j ≠ k` and `Shape (X k)`. Then `∑ j, rowLabel c₀ (X j)`
and `∑ j, rowLabel c₀ (swapRep (X j))` form a transposed pair. The proof applies
`IsTadicTransposePair.sum` with `rowLabel_shape` at `k` and `rowLabel_tempered`
elsewhere. `rowLabels_tadic` restates this with `exists_fin`. The two sums become
`∑ i, tadicMultisegment (ρ i) (B i) (A i)` and
`∑ i, tadicMultisegment (ρ i) (A i) (B i)` with `A i, B i > 0` and every `ρ i`
unitary.
