# Spherical words at tame places of a KP trace cover

Fix a trace cover, a finite right invariant measure on its automorphic
quotient and a finite set $V$ containing the non-tame finite places. At each
finite place outside $V$ take the splitting `tameSplit`, a Haar measure and a
nonzero field element. The latter can in particular be a uniformizer.
`KPTraceCoverData.tameParameter` reads the standard scalars of the resulting
`kpCoverStandardTest` operators on the level-fixed part of an automorphic
subspace by `kpLocalSphericalParameter`, with its default value when the
scalar equations have no solution.

Let $B$ give an orthogonal decomposition of the discrete spectrum into
irreducible subspaces. Suppose $T$ is trace class, with genuine discrete
range fixed by all the indicated lifted integral subgroups. For a finite
word $l$ of standard tests and adjoint tests let $H_l$ be the corresponding
operator product. Write $b_X$ for `kpDiscreteTraceWeight` and $u_X$ for the
family of tame parameters of $X$. Then `tameWordTrace` gives

$$
\operatorname{tr}(H_l T)=\sum_X b_X\prod_{a\in l}
  \operatorname{heckeLetters}(u_X,a)
$$

as an unconditional sum over subspaces, counting the letters with repetition.
For each place and test index the $L^1$ norm of the local test bounds the
absolute value of the standard scalar uniformly where $b_X\ne 0$.

The local orbit map is continuous by restriction of the adelic orbit map
through the inverse of the homeomorphism of local covers. The open splitting
provides the topological hypotheses and the compact level. Triviality of the
modular character gives inversion invariance of Haar measure. The zeroth
standard test is the identity and the final one is a unit. The local models
from `exists_tameTraceModel` therefore supply the remaining hypothesis of
`kpDiscreteWordTrace`. Its letter scalars unfold to `heckeLetters` on the
same parameters for all words. The construction of $T$ is a separate issue.
