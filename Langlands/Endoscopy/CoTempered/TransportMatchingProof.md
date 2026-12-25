# Proof of `TransportMatchingStatement`

`transportMatching : TransportMatchingStatement` proves that principal matching
moves from the source key `y` of a GL transport `Y` to its target key `x` along
the pullback by `Y.changeGL` (module `TransportMatching`).

## Proof

1. The connected test `t'` at `x` is the cast of `t` along `hg`: from `HEq t t'`
   and `cast_heq`.
2. The Haar measures: `Y.SameHaar` says that `Y.changeGL` carries the Haar
   measure at `x` to that at `y`. Pushing forward by `Y.changeGL.symm` and
   using `Measure.map_map` and `symm ∘ changeGL = id` gives that
   `Y.changeGL.symm` carries the Haar measure at `y` to that at `x`.
3. By the presentation of the matching at `x` it suffices to verify every row
   `S ∈ rows'`. Choose `R ∈ rows` and a change `c : R.Change Y.changeGL.symm he
   (connectedMap hg) S`. The row `R` holds for `f` and `t` by the presentation
   at `y`. `PrincipalCuts.Row.Change.matches` moves it to `S`. Its hypotheses
   are the two measure identities (step 2 and `connectedMap_haar`), the
   restriction identity `connectedMap_test` for the cast test, and
   `f z = (f ∘ Y.changeGL) (Y.changeGL.symm z)`, which is
   `Y.changeGL.apply_symm_apply`.

The argument is that of `GLComparison.matching_of_rows` in
`Classification.SwapPrincipal` with the coordinate change inverted.
