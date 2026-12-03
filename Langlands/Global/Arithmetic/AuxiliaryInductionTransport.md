# Transport of induced classes through a topological group isomorphism

Suppose two finite-index open embeddings of a group \(H\) into \(G\) and \(J\)
correspond through a topological isomorphism \(e:J\to G\).
`continuousTransport_continuousRestrict_induceAlong` identifies restriction
along \(e\) of induction to \(G\), with its carrier moved to the target
universe, with induction to \(J\). The source and target group universes
and the inducing carrier universe are independent.

On actual representations, an equivariant function \(f\) turns into
\(f\circ e\), with inverse given by precomposition with \(e^{-1}\). The
commuting square of embeddings gives left equivariance and multiplicativity
of \(e\) intertwines the right actions. This equivalence gives the equality on
representation classes, which generate the exact Grothendieck group.
`continuousTransport_continuousTwist` uses the same generation principle and
the transported coordinate equivalence of a finite-dimensional representation.
That equivalence intertwines the scalar twists because it is complex-linear.

These are consequences of the equivariant-function induction in
`ExactInductionConjugation` and the carrier change in `ExactUniverseTransport`.
