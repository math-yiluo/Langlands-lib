# Common regular representatives in the covering Levis

`CentralizerCover.TorusModel.Cell.points` puts a finite family of
representatives in the Lie algebra of every cocharacter Levi of the
cover. This is the centralizer comparison used when passing between the
integrals for the simply connected group and for its Levis in
Waldspurger, *À propos du lemme fondamental pondéré tordu* (2009),
§4.4, pp. 144–147.

Write $R_{\rm sc}$ for the preimage of the common Levi and $J$ for the
simply connected cover. `CentralizerCover.Representatives` takes vectors
in $\operatorname{Lie} R_{\rm sc}(F)$ with finite index set. The image of
each vector in $\operatorname{Lie} J(F)$ must have nonzero discriminant
and its full scheme centralizer must be represented by a maximal torus.
No classification of the indices by rational orbits is asserted here.

## Two centralizer inclusions

A generic cocharacter of the split torus defining the common Levi
has the same centralizer as the whole torus. Lifting the cocharacter
by `CoverPreimage.exists_preimage_cocharacter` realizes $R_{\rm sc}$
as the centralizer of a cocharacter $a$ in $J$. If $x$ belongs to its
Lie algebra, the image of $a$ fixes $x$. Since the scheme centralizer
of $x$ is commutative, all its points commute with the image of $a$,
including after arbitrary change of test scheme. Thus the whole
centralizer is in $R_{\rm sc}$.

`Toral.stabilizer_le` evaluates this containment on rational points.
`Toral.lie_le` applies it to a tangent vector $z$ with $[x,z]=0$,
using `Lie.mem_elementCentralizerLie_of_lie_eq_zero` to pass from the
bracket to the tangent space of the scheme centralizer.

## Realization in each cell

`Cell.rS` is the common inclusion in the covering Levi followed by the
inverse of the cell isomorphism. Its composite with the cell inclusion
is the original inclusion in $J$. The same identity holds on rational
points and differentials. It gives the injection `lieEmbedding` and the
equality `points_image` of the ambient representatives across faces.
The Haar measure of the cocharacter Levi is normalized on the compact
open preimage of the integral subgroup of $J$.

`points_stabilizer` identifies the image of the cell stabilizer with
the ambient one. Equivariance gives one inclusion. For the other,
lift an ambient stabilizer element through $R_{\rm sc}$, map it into
the cell and use injectivity of the differential of the cell inclusion.
`points_centralizer` uses the factorization of differentials to place
the Lie centralizer in the cell as well. These arguments leave the
choice and matching of stabilizer and quotient measures separate.
