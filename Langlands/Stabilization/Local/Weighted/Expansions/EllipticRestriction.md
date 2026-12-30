# The image of the elliptic generators

`EllipticRestrictionStatement` gives the spectral argument for the lemma
in Mœglin–Waldspurger, vol. 1, III.2.4, pp. 329–332, conditional on the
decompositions and operator identifications in its proof. It also gives
the multiplicity identity (3) on p. 330.

A `Model` consists of a smooth admissible finite-length action $\pi$
and an invertible operator implementing the twist. On the ambient group
the twist is the identity and the operator $T$ commutes with $\pi$.
`character` takes the finite-rank trace of the integrated action composed
with this operator. The two measures are the fixed Haar coordinates of
the spectral map (2). At the base point $t$ the restricted insertion is
$\pi(t)T$.

A `Label` pairs a model with its fixed-vector and rank-one tests. The
two spans use only the labels passing the tests. The ambient span is
formed inside the full spectral span. `Matches` places the smaller test
in a comparison of all the conjugate constituents with the ambient test.
`Identifies` requires an equivalence of group representations carrying
the diagonal insertion to the indicated operator.

The hypotheses on the two families are as follows.

* `Restricts` supplies (7) for each ambient label. The restricted operator
  permutes the summands. Each fixed summand is identified with a smaller
  label with matching tests.
* `Lifts` supplies a common ambient model for each smaller label. After
  restriction it has $n>0$ copies of the smaller action with its operator,
  as in (4) after the normalized changes of coordinates. On the ambient
  side the commuting insertion permutes the summands of (6). Each fixed
  summand is identified with an ambient label whose tests match the given
  smaller ones.

Under these hypotheses the unique spectral map sends the character of
the repeated model to $n$ times the smaller character, and the image of
the ambient span equals the twisted span. The hypotheses concern operators
and their models. In applying this result to Arthur's elliptic spaces one
must still supply the discrete inducing data, the normalized intertwining
identifications, and the realization of the two generating families.
