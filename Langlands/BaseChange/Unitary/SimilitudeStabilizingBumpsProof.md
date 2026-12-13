# Stabilizing bumps at a regular elliptic similitude norm

`similitudeStabilizingBumps` proves `SimilitudeStabilizingBumps D` at the finite place `D.v₁`. Fix a regular elliptic element $g$ and an element $u$ whose ordered norm is geometrically conjugate to the diagonal image of $g$. The construction gives two Schwartz–Bruhat functions. Their stable orbital sums are both the indicator of the same region of regular elliptic stable classes. Each individual orbital integral at the given pair is nonzero.

## Origin and scope

The model is L. Clozel, *The fundamental lemma for stable base change* (1990), Lemma 6.5(a), printed p. 289, and the discussion of nearby norms and submersion on printed pp. 292–293. The argument here is local. It spells out the extra choices needed to cover all rational classes and to use the specific quotient measures in `SimilitudeGlobalTests`. It does not deduce the inert comparison from the split-place construction in J.-P. Labesse, *Fonctions élémentaires* (1990), printed pp. 528–529.

## Measures and finite fibres

`exists_similitudeStabilizerMeasures` fixes the two families before either function is chosen. It gives compatibility with ambient Haar and both geometric measure transports for every regular base point. The normalization on regular centralizers assigns volume one to the largest compact open subgroup. For the restricted group the proof of unimodularity uses the unique place above the stabilizing place supplied by the datum.

`nonempty_similitudeOrdinaryRepresentativesAt` and `nonempty_similitudeTwistedRepresentativesAt` supply finite systems of rational orbit representatives. The proof uses split coordinates for a torus centralizer, Hilbert 90 over a splitting field, and finiteness of local power classes and torsion. For a nonempty twisted fibre the ordered norm comparison first puts all its points in one geometric twisted orbit. An empty twisted fibre has an empty system of representatives.

## One region and two normalizations

The patches of `SimilitudeFinitePlacePatches` shift every representative through the same ordinary centralizer. In the twisted case the shift by the transported parameter $a$ changes the base point to $a^l g$. The inverse comparison at the shifted point proves that the new list is still exhaustive. The same calculation shows that the stabilizer along each section is constant.

`exists_similitudePatchWindowAt` chooses a compact open neighbourhood $V$ of one on which the power map is injective and open and the translated powers are regular elliptic and separated by stable classes. Use $V$ for the twisted sections and its power image for the ordinary sections. `SimilitudePatchWindow.region` proves equality of the resulting regions. The openness of the conjugation boxes follows from the tangent submersion theorem. For twisted conjugation, rigidity for the ordered norm implies rigidity for the twisted action by the calculation in `SimilitudeRigidTwist`.

`SimilitudePatchWindow.test` assigns each rational class on a side the reciprocal of the number of rational classes on that side. The weight on a box also divides by the positive finite quotient volume of the image of the conjugator set. The two numbers of classes may differ. The orbital sums nevertheless both equal one on the common region. Both vanish off it, where `SimilitudePatchValues.at_regular` uses the independently supplied finite systems. This also proves constancy within each fibre. The identity parameter puts $g$ in the region, so the two individual values at $g$ and $u$ are nonzero.

The compact open boxes control topological support. On the twisted side every support point has a regular elliptic stable norm. On the ordinary side `IsSimilitudeRegularAt.of_stablyConjugate` transports elliptic regularity using centrality of the scalar torus. This gives both clauses of the cutoff.
