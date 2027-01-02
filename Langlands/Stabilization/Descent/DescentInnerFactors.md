# Unit factors on the inner rows

`DescentInnerFactorsStatement` isolates the root calculation behind the
identity case of MW III.6.3. It starts with `DescentGeometry.Row.Realized`
at the given parameter and nonstandard triple. The order of the covers in
VII.5.2 (1) is the derived cover of $\bar H$ first and that of $G'_\epsilon$
second. The index $i$ runs over **all** signed roots on the second cover.

The reason to expect the statement is that `TwistedInnerForm.compatible`
transports a geometrically inner twist to an inner twist of the chart.
An inner automorphism preserving a pinning is trivial. Consequently each
absolute root has period one. The coroot pairing with its orbit sum is
then two, excluding the multipliable case by `Geom.short_orbitOf`.
Both crossed alternatives in `Row.Matched` require a short root. The two
absolute lifts therefore agree, and `Row.Realized.scale` gives $b(i)=1$.
These universal conclusions require no choice of a root in rank zero.

This is a derived statement. Realization of the row is an input. Identifying
the two pinned covers over the base field and comparing their measured
presentations are separate steps.

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue* (2016),
`moeglin-waldspurger-2016-twisted-stabilization-1`, III.6.1 (1), p. 376,
and III.6.3, p. 383, SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`,
and `moeglin-waldspurger-2016-twisted-stabilization-2`, VII.5.2 (1), pp. 814–816,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
