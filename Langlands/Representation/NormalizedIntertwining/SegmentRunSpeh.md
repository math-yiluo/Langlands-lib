# The exchange of two unlinked items

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunSpeh`.

MW §I.6.3 (ii) (`UnlinkedSpehPairStatement`, module `SpehPairHolomorphy`) for blocks whose
numbers of members are given up to equality, and the segment data of the combinatorial argument
(module `SegmentRunCombinatorics`) for square-integrable blocks with Speh parameters.

## Declarations

- `SpehLinked`: MW's linkedness of the triples of two Speh blocks at `s`, word for word the
  condition of `UnlinkedSpehPairStatement`: (1) `ρ ⊗ |det|^{i Im(c − c')} ≅ ρ'`, (2)
  `a − a' − (t − t') ∈ ℤ`, and (3)(i) or (3)(ii).
- `SpehSameLine`: condition (1) for segments `i`, `j` at the imaginary part of `t₀ i − t₀ j`.
- `spehSegmentData`: the segment data of the members `t₀ i + k i/2 − j` of square-integrable
  blocks with segments `Δ i` and unitary bases `ρ i`: `top i = k i/2 + Re t₀ i`,
  `t i = (length Δ i − 1)/2`, and `SameLine i j` is `SpehSameLine` in either order.
- `spehSegmentData_linked`: if the Speh triples of two items at their centres are linked
  (`SpehLinked`), the items are linked in `spehSegmentData`. The real endpoints of the Speh
  blocks are the item intervals `lower`, `upper`, and the imaginary parts of the centres are
  those of `t₀`.
- `nonempty_range_equiv_blockImage`: the range of the value of a rational family at real
  exponents is equivalent to `blockImage`, through `yEquiv`.
- `unlinkedSpehPair_holomorphic`: `UnlinkedSpehPairStatement` for two blocks whose numbers of
  members `L₁ = k + 1`, `L₂ = k' + 1` are given up to equality. If the triples are not linked,
  the exchange is holomorphic at `s` and the exchange in the other order is holomorphic at the
  exchanged point.
