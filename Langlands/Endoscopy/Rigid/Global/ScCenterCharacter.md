# The simply connected central character at a place

In Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §§4.2–4.4, the first central factor
\(\dot y'_v\) is paired with the localization of the lift to \(G_{\rm sc}\).
`CoverDiagram.scFactorAt` gives the corresponding input to
`CoverDiagram.correction` from a factorization in dual torus coordinates.

First, a valid pair for which the map from the simply connected derived
cover to the group is an isomorphism has trivial algebraic fundamental
group. The proof keeps the default maximal torus and takes the given
cover as the presentation. Every geometric cocharacter lifts by the
inverse of the isomorphism and thus belongs to the coroot image.
Comparison transfers the conclusion to the default presentation.

For the pair \(Z_{\rm sc}\to G_{\rm sc}\) the cover in this argument
is the identity. Hence the image of the augmentation ideal acting on
\(\pi_1(G_{\rm sc})\) is zero in \(\pi_1(G_{\rm ad})\).
`scPlusLattice` identifies the latter group with the character lattice
of the plus center. `scPlusCharacter` uses the inverse identification to
view any central character in this plus center.

`scFactorAt` applies this construction to the character descended in
`AdjointTorusLift`, then uses the component at \(v\) of the diagonal.
The factorization supplied as input may depend on \(v\).
`scFactorAt_apply` evaluates on the class of a cocharacter after changing
presentation and completing. The projection on the diagonal undoes
completion on representatives, the inverse lattice isomorphism undoes the
quotient map, and evaluation recovers the original simply connected factor.
