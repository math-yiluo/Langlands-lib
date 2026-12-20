# A character basis for finite-index induction

Let $S$ be a subgroup of index $n$ in $G$, and let $\theta$ be a complex
unit-valued character of $S$. Suppose there are $n$ distinct characters
$\xi_i$ of $G$ restricting to $\theta$. Then the induction of $\theta$
has a basis in which every element acts diagonally by these characters.
This gives the representation-theoretic calculation needed when a
character descends along a quadratic norm.

`CharacterInduction.expansion` sends a vector $x$ to the function
$$
g\longmapsto \sum_i x_i\xi_i(g).
$$
The restriction identities make it left equivariant. Dedekind independence
of characters (`linearIndependent_monoidHom`) gives injectivity after
forgetting from complex units to complex numbers. The target is the
function model of `FiniteRepresentation.induce` applied to the scalar
line `characterRepresentation`. By `FiniteRepresentation.rank_induce`
it has dimension $n$. Thus `CharacterInduction.equivalence` is a linear
isomorphism. Evaluating both sides at $t$ reduces the intertwining identity
to multiplicativity at $tg$, since induction acts by right translation.

`diagonalRep_induction` applies this calculation to characters of the
multiplicative group of a finite completion. Surjectivity of `artin`
preserves distinctness on the Weil group. Given a subgroup of the required
index and a common restriction there, the resulting intertwiner works on
the full Weil–Deligne source with trivial Deligne action on the induction.
The comparison here is algebraic. The continuity of the diagonal parameter
is proved in `ProductFiniteModel`.
