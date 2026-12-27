# Galois action on the normalized first chart

Write $C\subset A$ for the quotient and cover rings on the first affine
chart, $F\subset E$ for their fraction fields, $T$ for the field of the
finite lift and $N$ for the integral closure of $A$ in $T$.
`FiniteLift.baseAction` is the action of $\operatorname{Gal}(T/F)$ on $N$.
The underlying construction `normalizationAction` only needs a common
bottom ring $C$ acting compatibly through $A$ and $F$, with $A$ integral
over $C$. An element of $N$ is integral over $C$ by transitivity. Its
Galois translates are therefore integral over $C$ and hence over $A$.

The action on the image of `normalizationMap` is the deck projection by
`deckProj_on_chart`. The action on integral character evaluations is given
by the descended lattice action by `baseAction_vector`. On restricting to
$\operatorname{Gal}(T/E)$ the formula agrees with the ordinary action of
the cover Galois group.

`chartDecomposition` is the stabilizer of an ideal. Equivariance of the
chart map sends decomposition elements to decomposition elements and
inertia elements to inertia elements at the contracted ideal. Thus for a
prime $q$ of $N$ we have `deckProj_stabilizer` and, since deck inertia is
trivial, `deckProj_inertia`. An element of inertia at $q$ consequently
fixes $E$ pointwise. Regard it as an automorphism over $E$ to get one
direction of `mem_base_inertia_iff`. The other follows by restriction of
scalars, since the action on $N$ is unchanged. This identifies the two
inertia groups inside $\operatorname{Gal}(T/F)$.
