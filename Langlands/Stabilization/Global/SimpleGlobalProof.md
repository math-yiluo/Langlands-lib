# Realizing the prescribed member

`simpleGlobal` proves `SimpleGlobalStatement` from `SimpleGlobalLemmas`.
The family system of the simple family \(J\) is `J.system`, which is by
definition `B.family J.datum J.ell J.σ`.

## Lifting at the simple member

Unpack the joint spectral model supplied by `InfiniteModel` and apply the
second conclusion of `SimpleInfinityStatement` to the joint orbital pair
`D.joint`. This gives `D.joint.Lifts`.

At a finite place \(p\) use the valuation and the nonarchimedean local
field structure of the completion `FiniteCompletion F p`. Its
characteristic is zero by injectivity of the map from the number field.
`FiniteModel` provides a local family with a geometric simultaneous
transfer, an elliptic datum with `SimpleGeometry`, and the `FromLocal`
comparison of the orbital pair `D.place p` with that datum. Apply
`SimpleFiniteStatement`, with the Levi, coordinate, descent and row
comparison results of `SimpleGlobalLemmas`, and take its third
conclusion. This gives `(D.place p).Lifts` for every finite place.

These two conclusions and the nonvanishing symmetric source test are the
hypotheses of `BlockLiftingStatement` for the realization `D`, with the
global inputs from `SimpleGlobalLemmas`. Its conclusion
`J.system.Lifts e`, the reverse range inclusion at the member \(e\), is
the first assertion.

## Projection to the member

Apply `HeckeFamilyStatement` to the admissible system with its symmetric
forward transfers. Its fourth conclusion, at \(e\) and with the lifting
just proved, gives the surjectivity of `J.system.member e` and the
transported embedding assertion `T.Embeds`.

For the explicit witness, lift the prescribed representative \(g\) to a
compatible family \(Y\) by this surjectivity. Membership of \(Y\) in the
compatible submodule contains the existence of a common source test
\(f\) with `J.system.Matches f Y`, and \(Y\) maps to \(g\).
