# Preserving the regular spans at every depth

`depthDistributionTransfer` proves `DepthDistributionTransferStatement`.
It restricts the regular Lie comparison of Mœglin–Waldspurger VII.9.2
to neighborhoods given by lower bounds on all character valuations.
The restriction uses the successive toral labels of Waldspurger,
*Endoscopie et changement de caractéristique, intégrales orbitales
pondérées*, §7.1.

## Reading depth from a label

Changing a toral representative by a Levi Weyl element reindexes the
characters by its inverse. Thus one can test the depth bound on any
representative. Given `HasLabel`, choose an admissible representative of
the label orbit and apply the Weyl element relating the two labels to the
toral point as well. Its geometric orbit is unchanged. Now
`HasToralLabel.inPiece_iff` and the valuation identity of the grading
identify the bound on each character with membership in the filtration
piece. Splitting on the graded valuation includes the case of valuation
infinity.

Two parameters matching across fields have the same label orbit, so
their depth tests agree. Within one field, uniqueness identifies the
map on parameters with transport by a paired labelling. The commuting
square for the label map and its preservation of all pieces give
equivalence of the two depth tests. Surjectivity then gives equality
of the image with the entire second depth set.

## One transpose for all the restrictions

The rank bound and lattice hypothesis give the prime tests for the
labellings and `rankUniformTransfer`; `not_dvd_parameterModulus` supplies
the prime exclusion for the parameter modulus. `exists_center_clearing`
gives a clearing, and lattice comparison with `fixedOrbitIndex`
identifies the coefficient of every clearing. For
the target field, surjectivity of $j'$ lets the second detection
hypothesis use the indices $\kappa(j'q)$. Applying
`OrbitalGerm.matchingEquiv` once gives the transpose on the full
family of generators. Mapping a span and using the depth image equality
now gives the asserted image of each restricted span.

Fix a target parameter of depth at least $r$. Lift it by the paired
matching. The common label puts the lift in the corresponding source
set, so both local rescalings apply with precisely the required integral
conditions. The reduction identities come from the comparison in
`rankUniformTransfer`, which takes the two assumed instances of
`WeightedFacetIndependenceStatement`, one in the universes of each
based datum. Comparing the rescalings with the reduction identities
multiplies the two source values by the same scalar. Commuting it past
the lattice coefficient gives the target equation. On each generator
of the restricted span this is exactly the equation for the linear
forms, since its partner has depth at least $r$ too. `LinearMap.eqOn_span`
extends the equation to every distribution in the span.
