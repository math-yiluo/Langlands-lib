# Sigma compactness of locally split covers

A surjective homomorphism to a sigma compact topological group with an open
local splitting and a countable kernel gives a sigma compact covering group
in the topology `LocalSplitData.topology`. In particular the countability
condition holds for finite kernels.

The open subgroup admitting the splitting is also closed, so it is sigma
compact. Its coset space is discrete and is a continuous image of the
sigma compact base. It is Lindelöf and therefore countable.
`LocalSplitData.cosetLift` chooses a point above the representative of each
coset. The translates of the lifted subgroup by those points and by the
kernel cover the entire group. Each translate is a continuous image of the
sigma compact splitting subgroup. `LocalSplitData.sigmaCompactSpace` takes
their countable union.

For a central cocycle extension of a general linear group over a
nonarchimedean local field, `sigmaCompactSpace_localCover` applies this
construction using the countable coefficient group. The coefficient of an
element of the projection kernel determines that element, so the kernel
is countable. The topology also gives Hausdorffness, local compactness and
total disconnectedness. With these hypotheses the central-character form of
Schur's lemma in Renard, III.1.10, gives
`exists_centralCharacter_of_irreducible_localCover` for smooth irreducible
complex representations.
