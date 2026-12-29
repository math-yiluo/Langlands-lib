# A common lift of the endoscopic element

Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §4.2, fixes \(s_{\rm sc}\) before making
the local central choices. `CommonLift` uses a global standard endoscopic
datum for the Weil pullback of a matrix dual model and compatible maximal
tori for \(G\to G_{\rm ad}\). It records one conjugator \(g\), coordinates
for \(gsg^{-1}\), and a character on the adjoint torus lattice agreeing
with these coordinates on the coroot lattice.

`CommonLift.nonempty` assumes the matrix theorem
`MatrixSemisimpleMaximalTorusStatement` on containment of a semisimple
element in a maximal torus. It applies this to \(s\). The given torus
embedding is a matrix torus by the weight formula and is maximal by the
centralizer condition. Conjugacy of maximal tori supplies \(g\), and
`CompatibleChoices.exists_scLift` gives the common lift in these coordinates.

Over a number field, `localFactors_nonempty` works for every such lift
and any `CentralAdjustment` of the localization. The central multiplier
belongs to the same dual center after both Weil pullbacks. Its coordinates
\(z\) are trivial on coroots by `dualModelCentre`. The character
factorization from `AdjointTorusLift` therefore applies to
\(z\,s/(s_{\rm sc}\circ P)\) in torus coordinates, where \(P\) is the
map of cocharacter lattices.

`LocalFactors.projected_eq` multiplies the two factors with the fixed lift
and projects back to the original torus. Centrality lets the multiplier
commute with \(g\). `projected_datum` shows that conjugating back gives
exactly the element of the adjusted local ordinary datum. The local
adjustments can be chosen by `localAdjustment` using only the local
coboundary conditions of the global datum. The calculation here concerns
the projection to the ordinary datum.
