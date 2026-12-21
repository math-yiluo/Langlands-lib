# From a fixed central average to a supercuspidal comparison pair

`IsKPCuspWindowPair.comparison` turns a supercuspidal window pair for a prescribed compatible genuine central character $\Omega$ into a `KPComparisonPair` at a place where the second auxiliary condition is false. The ordinary test is unchanged. The new covered test has the original central average for $\Omega$ everywhere, and orbital matching holds for every compatible genuine character. This allows the inverse coefficient condition on the prescribed average in `IsKPCharacterLiftWithCentre.exists_selectingWindowPair` to survive the conversion.

The field is nonarchimedean local of characteristic zero. The rank and cover degree are positive, the field contains the required roots of unity, and the twisted cocycle satisfies the diagonal formula with the Hilbert pairing or its inverse. The ordinary character has open kernel. Its average over the full ordinary centre uses the scalar identification and the pushforward of the measure on the multiplicative group.

## Central characters and determinant classes

The homomorphism `kpCoverDetClass` takes the determinant of the projection modulo $n$th powers. Its target is finite by the local power index theorem, and it is locally constant because its kernel is open. Apply `kpCentralClassTest` to this homomorphism using $\Omega$, which is continuous by compatibility on scalar powers. This preserves the prescribed average.

A central element of trivial determinant class is a product of a coefficient element and a scalar power lift by `exists_scalar_power_of_mem_center_of_det`. Hence all compatible genuine characters agree with $\Omega$ there. Every conjugate of a normalized star has trivial determinant class, since the star projects to an $n$th power. The lemma `kpCentralClassTest.average_on_kernel` therefore identifies the integrands in each covered orbital integral for the new and original tests. The ordinary averages agree by `centerAverage_scalar`. This proves the required matching for all compatible characters.

## Constant terms and orbital vanishing

A subgroup projecting bijectively to a standard unipotent radical is closed by uniqueness of the radical splitting. It lies in the determinant class kernel because its projection has determinant one. Thus `kpCentralClassTest.constant_term` preserves the covered supercusp condition. To obtain orbital vanishing away from the elliptic locus, apply the two-block constant term criterion to the canonical radical splittings, using unimodularity of the cover. Then `HasZeroKPNonellipticOrbits.vanishing` passes to the base quotient measures in the comparison pair. On the linear side the window already has vanishing constant terms, and `cuspFormOrbitalVanishing` gives the corresponding orbital vanishing.
