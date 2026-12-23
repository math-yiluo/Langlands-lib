# Transport of the torus pairing from a common Weyl action

The comparison of transfer factors in Mœglin–Waldspurger I.6.3(13)
requires comparing torus pairings for different actions. `WeylCup.Model`
packages a sufficient set of data for this step. It consists of a pair of
cycles $x,z$ over $H$, a logarithmic evaluation with invariant map over
$\Gamma$, a reference action $j:\Gamma\to H$, and a Coxeter system
acting through $H$ trivially on the coefficients. Conjugation by $j$
permutes the simple reflections as specified by the action on the Coxeter
group. Each simple reflection must pass a [local test](WeylDescent.md).
The value at $j$ defines `Model.reference`.

A `Specialization` gives a Weyl twist $i$ of $j$ and a logarithmic
pairing on the complexes of interest, with the geometric action pulled
back by $\pi:\Gamma\to G$. It maps the geometric complex to the one
restricted along $i$ and maps the dual complex in the opposite direction.
The maps must be [adjoint on periods](TorusLogNaturality.md).
`Represents` gives two elements exhibiting the differences between the
transported representatives and the desired ones as boundaries.

For cycles $y,w$ satisfying `Represents`, `Specialization.pair_eq` proves
that the specialized pairing on $y,w$ equals `Model.reference`. The proof
removes the dual boundary, uses naturality to move the geometric map
across the pairing, then removes the geometric boundary. Weyl descent
identifies the remaining value at $i$ with the value at $j$. Constructing
the common cycles and the two boundary witnesses for a specific family
of tori is a separate problem.
