# Principal matching along the coordinate change of a GL transport

`TransportMatchingStatement` is the matching half of the change of key in
Lemma 4.4.4 (1) of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets* (§4.4, pp. 89–91). There the twisted GL character at the
positive key of `ψ` is compared with the one at the positive key of the Aubert dual
`ψ̂`; the scalar of the comparison is `β`, defined in §4.1. The comparison is
computed with test functions moved from one GL group to the other, and the
moved test function must still match the same test function on the classical side.

## Statement

Let `Y : PacketTable.GLTransport D y x H` be a GL transport from the key `y`
to the key `x` (module `Classification.LocalAubertInput`). Its coordinate change
`Y.changeGL : (D.gl x).glGroup.X ≃ₜ* (D.gl y).glGroup.X` intertwines the two
twists. Assume:

- `hg : (B.P y).group = (B.P x).group`, and
  `he`: the inverse `Y.changeGL.symm` intertwines the twist at `y` with that at `x`;
- `rows` and `rows'` present the principal matching relations at `y` and at `x`
  (`Transfers.PresentsRows`): a pair `(f, t)` matches exactly when every
  rational orbital row of the set holds for `f` and the restriction of `t`;
- every row `S ∈ rows'` is the change (`PrincipalCuts.Row.Change`) of some row
  `R ∈ rows` along `Y.changeGL.symm` on the twisted GL side and along
  `connectedMap hg` on the identity components;
- `Y.SameHaar`: `Y.changeGL` carries the Haar measure at `x` to that at `y`.

Then for every principal matching pair `(f, t)` at `y` and every connected test
`t'` at `x` with `HEq t t'`, the pullback
`Hecke.TestFunction.pullback Y.changeGL.toHomeomorph f`, the test `f ∘ Y.changeGL`
on the GL group at `x`, matches `t'` at `x`.

The hypotheses repeat those of `GLComparison.matching_of_rows` in
`Classification.SwapPrincipal` with the direction of the coordinate change
reversed. That theorem moves matching from a swapped key to its original key
along `changeGL`; this statement moves it from the source key of a transport
to its target key along `changeGL.symm`.
