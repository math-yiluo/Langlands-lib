# A finite filtration criterion for a parabolic coefficient

`ParabolicPair.CoefficientFiltration` describes a family of projections
from a parabolic pair module $W$ into zero Levi modules $E_i$. Each index
has a real height and a split parameter $\nu_i$. The projections jointly
detect zero. On the common kernel of projections of strictly lower height,
the projection at $i$ must intertwine both parabolic actions with the
normalized coefficient on $E_i$ for $\nu_i$. The common kernel is called
`level i` and is stable under both actions. This description allows several
indices at the same height. Finiteness of the index type is used in the
minimum argument.

For a parabolic center projection $p$ satisfying the right ideal
congruence and an ambient character function $\chi$, `support p χ i` is
the sum of the generalized central blocks on $E_i$ compatible with $\chi$
through $p$ and specialization at $\nu_i+\rho_P$. Assume the center acts
locally finitely on each $E_i$.

* `proj_mem_support` takes a Lie intertwiner from the parabolic restriction
  of an ambient module supported at $\chi$ with image in `level i`.
  Projecting to $E_i$ gives nilradical vanishing and the two Levi covariance
  identities. `parabolicEvaluation_mem_centralSupportOver` puts the
  projection in the indicated support.
* `first_nonzero` assumes every layer other than $i$ has zero compatible
  support. A nonzero test map has a nonzero projection, and one of least
  height must occur at $i$ by the preceding result. Thus the image lies
  in `level i` and projects nontrivially there.
* `isolatedCoefficientSubquotient` assumes in addition that the target
  coefficient $Z$ embeds into the coefficient on $E_i$, that its image
  contains the compatible support and that every vector of the copy lifts
  to `level i`. Inside this level take the preimage of the copy. Its
  projection followed by inversion of the embedding gives a surjection
  onto $Z$. The first two results give the image and kernel conditions of
  `IsolatedCoefficientSubquotient` from `ParabolicBlockComparison`.

The criterion abstracts the filtration by split weights in which the
nilradical raises height. It makes no assumption about the size of a
positive increase.
