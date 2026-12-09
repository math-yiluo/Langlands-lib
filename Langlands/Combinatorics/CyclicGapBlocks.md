# Block decomposition attached to a set of residues

Let `m` be a natural number and `t ⊆ {0, …, m-1}` a set containing `0`. The numbers `m - s`
(`s ∈ t`) cut `{0, …, m-1}` into consecutive blocks, and the block that ends just before `m - s`
has as its length the cyclic gap `gap_t(s)` of `t` at `s` (the least `k > 0` with
`(s + k) mod m ∈ t`, the function `cyclicGap` of `Langlands.Combinatorics.CyclicGapIdentityStatement`).
The module makes this decomposition explicit and proves the product identity

  `∏_{b < m} (Q^{m - blockStart(b)} - Q^b) = Q^{m(m-1)/2} · ∏_{s ∈ t} ∏_{k=1}^{gap_t(s)} (Q^k - 1)`.

The left side is the number of invertible `m × m` matrices over a field with `Q` elements whose
column `b` is supported in the rows `a < m - blockStart(b)` (see
`Langlands.Combinatorics.FlagLinearIndependentCount`). These matrix groups are the reductions of the
parahoric subgroups of `GL_m` over a local division algebra, and the identity puts their orders in
the form used by the cyclic gap identity `Langlands.Combinatorics.cyclicGapIdentity`.

## Statements

All declarations are in the namespace `Langlands.Combinatorics`. The hypotheses are named
`h0 : 0 ∈ t` and `ht : t ⊆ range m`; each entry below lists the ones its declaration takes.

- `blockStart m t b`: the largest `s ∈ t` with `s + b < m`, defined as the supremum of the
  filtered set (so it is `0` if there is no such `s`).
- `le_blockStart hs hsb`: every `s ∈ t` with `s + b < m` is at most `blockStart m t b`.
- `blockStart_mem_and h0 hb`, `blockStart_mem`, `blockStart_add_lt`: for `b < m`,
  `blockStart m t b ∈ t` and `blockStart m t b + b < m`.
- `blockStart_antitone`: `b ≤ b'` implies `blockStart m t b' ≤ blockStart m t b`.
- `exists_mem_iff_sub_blockStart_le h0 hb`: for `0 ∈ t` and `b < m`, there is `s ∈ t` with
  `b + s < m ≤ a + s` if and only if `m - blockStart m t b ≤ a`. This purely arithmetic equivalence
  rewrites the zero pattern "`M a b = 0` whenever some `s ∈ t` has `b + s < m ≤ a + s`" as the
  column support condition of `natCard_isUnit_matrix_of_column_support`. When `0 ∈ t ⊆ range m`,
  that zero pattern is the one describing the reduction of the parahoric order `𝔄_t`
  (`Langlands.HarmonicAnalysis.EulerPoincare.mem_parahoricOrder_iff_matResidue`); for indices
  outside `range m` it need not be.
- For `s < m` and `0 ∈ t`: `mem_setOf_cyclicGap` (`m - s` is an admissible step),
  `cyclicGap_pos` (`0 < gap_t(s)`), `cyclicGap_le` (`gap_t(s) ≤ m - s`) and
  `add_cyclicGap_mod_mem` (`(s + gap_t(s)) mod m ∈ t`).
- `add_notMem_of_lt_cyclicGap hk hkg hskm`: if `0 < k < gap_t(s)` and `s + k < m`, then
  `s + k ∉ t`.
- `sub_blockStart_sub_le_cyclicGap h0 ht hb`: for `b < m`,
  `m - blockStart m t b - b ≤ gap_t(blockStart m t b)`.
- `blockStart_sub_sub h0 ht hs hk hkg`: for `s ∈ t` and `0 < k ≤ gap_t(s)`,
  `blockStart m t (m - s - k) = s`.
- `prod_pow_sub_blockStart h0 ht Q`: for every real `Q`,
  `∏_{b ∈ range m} (Q^(m - blockStart m t b) - Q^b) =
  Q^(m(m-1)/2) · ∏_{s ∈ t} unnormalizedQFactorial Q (cyclicGap m t s)`.

## Proofs

The elementary properties of `blockStart` follow from `Finset.le_sup`, `Finset.exists_mem_eq_sup`
(the filtered set contains `0` when `b < m`) and `Finset.sup_mono`; those of the cyclic gap from
`Nat.sInf_mem`, `Nat.sInf_le` and `Nat.notMem_of_lt_sInf`, using that `m - s` is an admissible
step because `0 ∈ t`.

For `sub_blockStart_sub_le_cyclicGap`, write `s = blockStart m t b`. If
`m - s - b > gap_t(s)`, then `s + gap_t(s) < m`, so `s + gap_t(s) ∈ t` satisfies
`(s + gap_t(s)) + b < m`, and `le_blockStart` contradicts the maximality of `s`. For
`blockStart_sub_sub`, `s` itself is admissible for `b = m - s - k`; an admissible `s' > s` would
satisfy `0 < s' - s < k ≤ gap_t(s)` and `s' < m`, contradicting `add_notMem_of_lt_cyclicGap`.

For the product identity, each factor is written as
`Q^(m - blockStart b) - Q^b = Q^b (Q^(m - blockStart b - b) - 1)` (valid because
`blockStart b + b < m`); the powers `Q^b` multiply to `Q^(m(m-1)/2)` by `Finset.sum_range_id`.
The remaining product is matched with the product over the sigma set
`{(s, k) : s ∈ t, 1 ≤ k ≤ gap_t(s)}` (`Finset.prod_sigma`) by `Finset.prod_nbij'` with the
mutually inverse maps `b ↦ (blockStart b, m - blockStart b - b)` and `(s, k) ↦ m - s - k`: the
first lands in the sigma set by `blockStart_mem`, `blockStart_add_lt` and
`sub_blockStart_sub_le_cyclicGap`, and the two maps are inverse to each other by
`blockStart_sub_sub` and arithmetic.
