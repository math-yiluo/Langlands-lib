# Reduction of the ranks of vanishing cycles at a finite Fourier target

Laumon (1987), (2.3.2) and Corollaire (2.3.2.3), printed pp. 159–160, compute
the rank of the vanishing cycles from the specialization exact sequence and the
local rank formulas in Proposition (2.3.1.1)(ii)–(iii).
`fourierFiniteCycleRankReduction` proves `FourierFiniteCycleRankReductionStatement`.
It yields `FourierFiniteCycleRankStatement` from
`FourierFiniteVanishingCyclesStatement`, `FourierLocalRankStatement`, and the two
comparisons `FiniteTargetSpecialStalkStatement` and
`FiniteTargetNearbyStalkStatement`.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

`finiteTargetVanishingStalk_rank` first applies the stalk coefficient functors to
the specialization triangle. The chart triangle is distinguished by its
construction as a chosen cone, and `pointStalkCoefficientTriangle_distinguished`
preserves distinguishedness at the geometric special point. The coefficient
ring is a field via `Profinite.PadicAlgCl.constRingHom`. The two stalk
comparisons give finiteness of the first two vertices' cohomology and identify
their signed sums as `stalkRank` and `genericRank`.
`DerivedCategory.finite_homology_obj₃_of_distTriang` proves finiteness for the
vanishing cohomology, and `DerivedCategory.moduleEulerCharacteristic_of_distTriang`
computes its Euler characteristic as the generic rank minus the stalk rank.
Concentration in degree \(-1\) gives the sign change, so the dimension in that
degree is the stalk rank minus the generic rank.

The reduction specializes this argument to the Fourier transform. It maps the
isomorphism `finiteFourierStalkRestriction` through derived pushforward to
`Spec ℤ`, derived coefficient sections and degree-\(-1\) cohomology. The
resulting linear equivalence transfers finiteness and gives equality of the
target and chart stalk ranks.

`fourierRankDifference_slopeFormulas` subtracts the signed generic rank from
each of the two local rank formulas. At \(a = 0\),
`fourierBaseChangePoint_zero` identifies the point under \(a\) with the origin
over \(k\) by naturality of the zero section under field extension. Substituting
the stalk-minus-generic formula gives the claimed rank in each slope case.
