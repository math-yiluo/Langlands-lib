# Level sequences and iterated derivative chains over local fields

These are internal definitions and lemmas for the proof of the irreducibility assertion
in Zelevinsky (1980), Theorem 8.1, over an arbitrary nonarchimedean local field
(`Langlands.AllFieldBZ.LocalFieldPackage`, any characteristic). They encode a test on
successive actual derivatives, not a classification of multisegments or of their
representations. The sequence packages the simultaneous truncation of the last member
of every segment used in Zelevinsky's §6.6. The module follows the p-adic module
`Langlands.Representation.Derivative.HighestDerivativeChain`, with the truncation
`SegmentContentShift.lower` of the all-field segments in place of `Segment.dropLast`
and with determinant twists by an arbitrary smooth character.

## Level sequences

`lower_of_two_le` and `lower_of_not_two_le` evaluate `SegmentContentShift.lower`: a
segment of length at least two loses its last member, and a segment of length one
disappears.

For a multisegment `a`, `levelAt j a` sums the cuspidal ranks of its segments of length
strictly greater than `j`, counted with multiplicity. `maxLength a` is the largest
segment length, with value zero for the empty multisegment. `levelSequence a` lists the
levels starting at `j = 0` and stopping before `maxLength a`.

`levelSequence_eq_cons`: for nonempty `a` the head of the sequence is the total cuspidal
rank `(a.map Segment.rank).sum`, and its tail is the sequence of
`a.filterMap SegmentContentShift.lower`. The proof compares levels
(`levelAt_lower`: `levelAt j` of the truncation is `levelAt (j + 1)` of `a`) and maximum
lengths (`maxLength_lower`: the truncation has largest length `maxLength a - 1`, truncated at zero) by multiset induction,
distinguishing segments of length one from longer segments. `levelAt_zero` identifies
the zeroth level with the total rank, and `levelSequence_zero` gives the empty sequence
for the empty multisegment.

## Derivative chains

`DerivativeChain T ψ s n W` checks the orders in the list `s` from left to right: each
order `k` must be positive and at most the current rank, and the next representation is
the actual `generalLinearDerivative` of order `k` on `GL_(n-k)`. The empty list requires
the current representation to be nonzero, so the predicate tests nonvanishing of the
**final** representation with all orders legal (`derivativeChain_nil`,
`derivativeChain_cons`).

- `derivativeChain_iff_of_iso`: invariance under isomorphism, by induction on `s` using
  the action of the derivative functors on isomorphisms.
- `derivativeChain_twist_iff`: invariance under the twist by `η ∘ det` for every smooth
  character `η` of `Fˣ`. At each step the published comparison
  `CharacterTwist.generalLinearDerivativeTwistIso` identifies the derivative of the twist
  with the twist of the derivative; the same induction handles the remaining orders.
- `subsingleton_generalLinearDerivative`: a positive-order derivative of a zero
  representation is zero, through the mirabolic restriction
  (`MirabolicDerivativeContragredient.mirabolicDerivativeOfOrder_restriction`).
- `nontrivial_of_derivativeChain`: a representation with a derivative chain is nonzero,
  by induction on `s` from the previous lemma.
