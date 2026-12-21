# Parabolic cells in corresponding chart apartments

`Facet.DoubleCosetsStatement` is derived from Waldspurger, *Endoscopie
et changement de caractéristique, intégrales orbitales pondérées*,
§3.9 and Lemma 3.11, with the compatibility used in §5.3(3)–(6).
It expresses the conclusion in terms of actual representatives and the
motions they induce. The module states the existence and decomposition
and proves the transport identities below.

## Cells

Use a chart for \(G\), a rational parabolic \(Q=LU\) with the indicated
root sets, a full position compact \(K_v\), and a special base compact
at \(v_0\). The normalizing words may be inherited. The statement uses
two fields with the same residue field, good characteristic bound,
transport, invariant Euclidean frame, positions, root sets and residual
action. In each field the position compact is also mapped into the
corresponding compact of an enclosing chart, as in `FacetHeightLaw`.
One can use the identity inclusion.

`Parabolic.cell` for \(n\in G(F)\) is the set of \(g\) such that

\[
 n^{-1}(lb)^{-1}g\in K_v
 \qquad\text{for some }l\in L(F),\ b\in U(F).
\]

This is \(Q(F)nK_v\). `Parabolic.Cells` requires a unique index for
every \(g\). The two lists have the same finite index set and use
representatives in the respective special compacts. For the original
compact and each moved compact, `Projects` requires that membership of
\(lb\) implies membership of \(l\). This is the projection property
used for the compact volume factor of §5.3(3).

## Motions

`CellMotion` gives the common target position \(w\), common isomorphisms
of the additive grades at every rational depth in both the group and
the enclosing group, and residual actions there. The target satisfies
both position conditions, and admissibility in the group is preserved
at unchanged depth. `Representative` gives local points realizing the
motions via `Chart.GradedMotion`, full compacts at the target, and an
inclusion through the same group morphism. Thus the statement uses
the consequences of the normalizer parametrization needed for descent.
It does not select a particular abstract normalizer quotient.

Composition and inversion of `Chart.Carries` show that a representative
conjugates \(K_v\) onto \(K_w\) (`mem_conjugate`). Consequently
`mem_cell` rewrites the membership condition as
\((lb)^{-1}(gn^{-1})\in K_w\). The resulting translated cell has the
form used in `ParabolicCellStatement`.

`reduce_motion` identifies reduction after conjugation with application
of the given grade isomorphism \(\tau\). Pulling a test back by
\(\tau^{-1}\) therefore gives the conjugated inflation on the target
lattice, and both sides vanish off that lattice. This proves
`moves_of_graded`. To prove `action_motion`, lift a grade element to the
lattice and apply equivariance on both sides of \(g'n=ng\). Reduction
then gives \(\rho_w(g')\tau=\tau\rho_v(g)\). Applying the same result
to the image of this equation in the enclosing group proves
`Representative.outer_action`.
