# Dual norms from the full first subsystem

In the equality case of Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, III.6.2, p. 382, the identification
of the first root system gives \(N\widehat\alpha(s)=1\) for every dual
root. This is the norm step in the identification of the maximal datum
used in vol. 2, VII.9.7, p. 931.

`DescentDualNormsStatement` states this implication on a realized
`DescentGeometry.Row P p T`. It assumes that every absolute root is a
power of the twist applied to some `W.ambient j`. Here `j` ranges over
all roots of the second diagram and `W.ambient j` lifts the root indexed
by `T.τ j` in the first diagram. This is coverage by the first subsystem
\(R(s,t)\) of III.6.1, p. 377, with **all** absolute lifts retained.
The passage from equality in the dimension bound to this coverage is a
separate geometric input.

The type convention is I.1.6, p. 10. The first conclusion rules out
both type 3 (`Long`) and type 2 (`Short`). By `Realized.left_iff`,
coverage gives activity at the same `W.pair.mu` for every absolute root.
A type 2 root and the type 3 root with twice its restriction would
have the same norm character but opposite required values in the test
of VII.1.1, p. 749.
Thus the exponent in `Row.left` is one. The second conclusion is
`DescentDualDatum.Norms` for the very same `W.s`. It evaluates this
character on the sum of the lifted coroots over **one orbit** of each
absolute root, including a single summand for a fixed root. This realizes
I.1.6's identification of a dual root with a coroot on the source side.
The torus coboundary and the equivalence of global data are separate
consequences requiring the pinned dual comparison.

The source texts are `moeglin-waldspurger-2016-twisted-stabilization-1`
(SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`)
and `moeglin-waldspurger-2016-twisted-stabilization-2`
(SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
