# One covering measure for several representatives

In Waldspurger, *À propos du lemme fondamental pondéré tordu* (2009),
§4.4, p. 144, the measure on the stabilizer at $a^{-1}Ya$ is transported
from the stabilizer at $Y$ by conjugation. The measure on the covering
stabilizer is then chosen using the central Lie product. The following
compatibility argument allows this choice to be used for several
presentations of the same point upstairs.

`RationalLie.OrbitChart` consists of a regular toral Lie element $Y$,
its stabilizer and quotient measures relative to the model Haar
measure, and a representative $a$. Its `volume` is the stabilizer
measure pushed into $G(F)$ by $t\mapsto a^{-1}ta$. Equality of these
measures is a condition on the original data.

Suppose two charts $(Y,a)$ and $(Y',b)$ have equal projections

$$ p(a^{-1}\cdot Y)=p(b^{-1}\cdot Y')=X $$

where the dot is the adjoint action and $p$ satisfies
`IsCoverLieProjection`. The kernel of $p$ is the Lie centre, preserved
by every adjoint automorphism. Therefore equality of projections is
preserved by simultaneous conjugation. If $t$ fixes $Y$, the element
$a^{-1}ta$ fixes $a^{-1}\cdot Y$ and preserves the projection of
$b^{-1}\cdot Y'$. Injectivity of $p$ on the latter orbit implies that
it fixes $b^{-1}\cdot Y'$. Applying the same argument in reverse gives
the topological group isomorphism `OrbitChart.equiv` by conjugation by
$ba^{-1}$.

`equiv_map` proves that equality of `volume` makes this isomorphism
measure preserving. Both pushforwards agree after the measurable
embedding of the second stabilizer into $G(F)$ by conjugation by
$b^{-1}$. This embedding reflects equality of measures. `transportExp`
postcomposes a measured local exponential with a measure preserving
topological group isomorphism. Applying it to the product chart alone
in `OrbitChart.transport` changes the conjugation by $a$ to conjugation
by $b$, keeping the centre and covering charts unchanged.

`OrbitChart.common` uses `CoverTorusMeasuresStatement` for the first
chart. It obtains the stabilizer identification from the equivariance
and orbit injectivity of $p$, and completes the chosen covering measure
to an orbit measure using `CoverReduction.exists_orbit`. Transport and
`CoverReduction.normalized` now yield `NormalizedHaar` with this same
covering orbit measure for every chart satisfying both equalities.
The proof assumes the model and Lie projections, the local measure
existence statement, the regularity hypotheses and the stated prime
bound. It does not assert that independently chosen original measures
agree.
