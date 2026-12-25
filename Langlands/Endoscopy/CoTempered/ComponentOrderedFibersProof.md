# Bounded connected fibers with component-tempered input

`componentOrderedFibers` proves `ComponentOrderedFibersStatement`. Its first
assertion is literally the first assertion of `OrderedFibersStatement`, so the
proof takes it from `orderedFibers` (module
`Langlands.Endoscopy.CoTempered.OrderedFibersProof`): for a paired
multiplicity-free packet with bijective full pairing, the determinant action
determines the connected fibers.

For the second assertion, fix a local system `L`, an index `G` with
`L.ComponentTemperedInput G` and `StarTablePairings L G`, and a tempered key
`x` of degree at most `G.degree`. Write `B` for the table of
`StarBounded.cut G.degree L`.

- The determinant action of `L.table K` at `x` passes to `B`. The character and
  the twist are unchanged; the permutation of occurrences and its inverse are
  the original ones, carrying along the proof of the degree bound, and the label
  and weight laws are inherited. This is the first bounded conclusion.
- `ComponentTemperedInput` at the key gives `L.Character`, whose first part
  is `Paired` at the key. Its first component is unchanged by the cut, and the
  sign condition on each occurrence restricts to the occurrences of `B`.
- Multiplicity freeness on `B` follows from the injectivity part of the
  bijection `toSupport` in `ComponentTemperedSubset`: two occurrences with the
  same class have the same image in the support, hence coincide.
- `StarTablePairings` says that the full pairing of `L.table K` at the key is
  bijective. Injectivity restricts to `B`. An occurrence of `B` is an
  occurrence of the original packet together with a proof that the key has
  degree at most `G.degree`; this holds by assumption, so every preimage of a
  character is an occurrence of `B` and the bounded pairing is surjective as
  well.

Applying the first assertion of `orderedFibers` to `B` with these inputs gives
the fiber condition for every choice of reflections.
