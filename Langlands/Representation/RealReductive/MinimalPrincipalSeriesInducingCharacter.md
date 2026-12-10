# The inducing infinitesimal character in a minimal principal series

`ParabolicPair.zeroLevi_isInnerType_of_leviGroup` identifies the Lie algebra
of the zero Levi with that of the zero group of the full Levi. Both use the
same exponential test in the ambient algebra, since their images in the
ambient units agree. The identification conjugates their complex adjoint
actions and transports membership in the inner automorphism group from
`RealReductiveGroup.zeroReductive_isInnerType`. The realization of the
zero Levi is Wallach (1988), §2.2.6, pp. 50–51.

`ParabolicPair.exists_thetaStableCartan_zeroLevi` uses compactness of the
zero Levi of a minimal pair. Its maximal compact is the whole group,
so its compact Lie subalgebra is the entire Lie algebra. The Cartan
involution therefore fixes every Lie algebra element, including the
Cartan subalgebra obtained by the Engel subalgebra construction.

`MinimalPrincipalSeriesData.exists_inducingHarishChandraParameter` applies
the irreducible admissible character theorem to the Fréchet representation of
the zero Levi underlying the inducing Hilbert representation. Its intertwiners
from each finite-dimensional compact type lie in a finite-dimensional space of
linear maps, so the representation is admissible. Topological irreducibility
gives algebraic irreducibility of its Harish-Chandra module, and hence a nonzero
carrier. This passage uses Knapp (1986), Corollary 8.11, p. 213.

The character theorem gives scalar central actions when the zero Levi is of
inner type. Evaluating a scalar endomorphism at a nonzero vector shows that its
scalar is unique. The enveloping action preserves addition, multiplication,
and complex scalars, so the chosen scalars define an algebra character as used
by `HasSpecifiedInfinitesimalCharacter`.

`IsSplitCartan.exists_weightBasis_realRegular` chooses a weight basis and a
real-regular element of the split Cartan by avoiding the kernels of the real
parts of its nonzero roots. `MinimalPrincipalSeriesData.exists_inducingVermaCongruence`
works with any such real-regular element. In the dual of the finite-dimensional
Harish-Chandra space, take a weight with maximal real part at that element.
Every positive root operator annihilates this
weight space in the dual, since a nonzero image would have a larger real
part. A nonzero functional in the space therefore annihilates the image of
the mirror Verma right ideal with the corresponding Cartan eigenvalue.
The split-Cartan enveloping algebra congruence writes a central element as a
scalar modulo that ideal. Evaluation against the functional identifies this
scalar with the specified character. Subtracting the half-sum of positive
roots gives the parameter in `IsHarishChandraParameter`. This implements the
finite-dimensional central character computation used by Wallach (1988),
§§3.2.1–3.2.3, pp. 76–79, and §3.5.7, pp. 89–90.
