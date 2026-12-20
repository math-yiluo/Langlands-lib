# Unramified local Levi data and their weighted Lie families

The local integrals of Halleck-Dubé, *The weighted fundamental lemma for
non-split groups*, arXiv:2611.26750v1, §§16.1–16.6 and 17.9, use the Lie
lattice, rational classes in a stable Levi orbit and the local weight.
This module assembles these objects for a family of regular parameters.

`LocalLevi π ρ S` contains connected reductive groups $M\to G$ over a
nonarchimedean local field $F$, a smooth integral model of $G$ with
connected reductive special fibre, and charts for all the rational
parabolics with Levi $M$. Pinnings over $F^{\mathrm{sep}}$ descend with
the stipulated action through the unramified quotient $π$. Their tori
are identified over $F$ compatibly with the embedding and the lattice
coordinates. These coordinates identify the ambient roots with the full
index set of the datum and the Levi roots with $S$. Both Weyl orders are
invertible in the separable closure.

Fix a real frame $e$ for cocharacters. `LocalLevi.data` uses the map
`LeviHeight.project` and Euclidean measure in the relative space. It
uses the model Lie lattice and normalizes ambient Haar measure by giving
the model subgroup mass one. For every regular parameter $b$,
`LocalLieFamily` requires a rational point representing all toral vectors
above $b$ in the sense of `RationalPinned.Represents`, with a common
invariant scaling and root maps. It also requires a `LocalOrbit` and
compatible centralizer and quotient measures. `Standard` gives the
largest compact subgroup of each centralizer mass one. The underlying
family permits other centralizer normalizations. Further compatibility
between measures on different groups is outside this definition.

`LocalLevi.geometricLattice` spans the model Lie lattice over the
valuation ring of the separable closure. A vector is `Primitive` when
its multiples lie in this lattice exactly for scalars of nonnegative
valuation. `LocalLevi.Integral` requires the common torus to extend to
a closed torus over the integers with maximal special fibre and the
simple root vectors of both pinnings to be primitive in the ambient
lattice. `LocalLieFamily.Integral` also requires the scaling coefficients
to be units in the residue field.

`LocalLieFamily.family` takes these data to `LieUnitFamily`. The lemma
`weight` combines `LocalOrbit.weight` with `LeviHeight.weight` to express
the coset weight as the volume of the projected hull of the negatives of
the rational parabolic heights. Given `ToralIntegralStatement`, the lemma
`supported` proves that a single integral conjugate forces integrality
of $b$. It chooses a toral vector above $b$, uses the geometric
transporter and reads every character differential from the given
Cartan tangent. This does not require regularity of the reduction.

`LocalLieFamilyStatement` is the pointwise existence assertion for
rational class representatives and standard measures once a height
identification and a pinned representative over one toral vector are
given. Its mathematical basis is that an ambient-regular Cartan vector
has the same torus centralizer in both groups, rational classes are
controlled by torus cohomology and the local quotient measure is fixed
by the two Haar measures. The lemma `assemble` uses this statement,
`RationalPinnedStatement` and `LeviHeightStatement` to choose a standard
family for any invariant unit scaling, first fixing the root maps and
then making the choices at each parameter. For an integral pinning,
`LocalLieFamilyStatement.unit` specializes this construction to scaling
by one and proves integrality and standard normalization of the result.
