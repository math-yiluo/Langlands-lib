# Base change of a contracted product

Let \(D\) be a twist of an \(H\)-torsor \(P\) and a \(G\)-torsor \(R\)
by a second action of \(H\) on \(R\). For any \(b:T\to S\),
`D.pullback b` is a twist of \(P_T,R_T\) with output \(Q_T\),
where \(Q\) is the output of \(D\). The auxiliary action is
`TwistBaseChange.action b H R.X`, obtained by transporting a module
object along the monoidal functor `Over.pullback b`.

The quotient map is the composite
\[
 P_T\times_T R_T \longrightarrow (P\times_S R)_T
 \xrightarrow{q_T} Q_T .
\]
The first arrow is the product comparison of the pullback functor.
`TwistBaseChange.point_binary` checks this composite on points by
adjunction and the two projections. Applied to an action map it gives
the formula for pulling back scalar multiplication. Invariance,
equivariance and commutation of actions follow from the original
equalities on the composite test scheme. The pair consisting of the
first projection and the new quotient map is invertible by naturality
of the product comparison and preservation of isomorphisms.

`EquivariantMap.pullback` uses the same formula for the action on the
target. `TwistedTorsor.pullback_descend` shows that an invariant
equivariant map gives the same section whether it is pulled back
before or after descent. `TwistedTorsor.pullback_map` gives the
corresponding identity for comparison isomorphisms between twists.
Both proofs cancel the effective epimorphism from the product of the
pulled-back torsors and apply the defining equations over \(S\).
