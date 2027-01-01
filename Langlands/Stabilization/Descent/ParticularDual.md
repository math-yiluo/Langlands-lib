# The maximal datum at the specified matrix triplet

Mœglin and Waldspurger take the twisting class to be trivial and the maximal
endoscopic element to be the pinned dual automorphism in III.6.2, pp. 381–382.
They use this representative for the exceptional auxiliary computation in
VII.9.7, p. 931. The sources are *Stabilisation de la formule des traces
tordue*, `moeglin-waldspurger-2016-twisted-stabilization-1` (SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`)
and `moeglin-waldspurger-2016-twisted-stabilization-2` (SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).

`ParticularDual.MaximalStatement` isolates the matrix construction. Fix a
number field and the actual `GeometricCoefficients.Triplet` $X$. Write $t$
for `X.dualTwist`. The hypothesis on the prescribed cocycle is literal
equality with one. The other inputs are a positive exponent killing $t$,
a continuous homomorphic section $w\mapsto(\sigma(w),w)$ of `X.base.L`
whose matrices commute with $t$, and connectedness of the whole fixed set
`fixed X` in the complex matrix topology.

The output `Maximal X` uses `X.Datum`, so the localizations and the prescribed
cocycle are those of $X$. Its actual cocycle is one. The left coefficient
of the twisted element is $1$, hence `D.datum.s` is $t$. The group consists
of precisely the pairs of `X.base.L.group` whose matrix commutes with $t$.
It contains the given section. The fibre over one is the entire fixed group.
The identity-component condition in `EndoscopicDatum.dual_eq` explains the
connectedness hypothesis. Finite order in characteristic zero gives
semisimplicity. The commuting equation is closed and gives the required
conjugation formula with trivial multiplier.

`Maximal.Rigid` separately expresses triviality of the centralizer of this
fibre inside the ambient dual. This module states the matrix construction.
It does not assert rigidity or infer pinnedness, finite order, a section or
connectedness from normalization of the L-group. Those require geometric
comparisons when applying the construction in III.6.2.
