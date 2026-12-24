# Transporting the binary homomorphism to any root

Let $N$ carry a simple pair to the pair for $i$ as in
`KostantRootMaps.RootLift`. For normalized Kostant maps, `upperMap` and
`lowerMap` conjugate the two additive homomorphisms at the source by the
same representative $n$ of $N$. The all-test equivariance formula
`VectorGroup.IsTorusEquivariant.conjugateMap` and the character identity
of the lift give weights $\alpha_i$ and $-\alpha_i$ respectively.

`upperVector` and `lowerVector` are the tangents $e,f$ of these maps.
They are in the respective weight spaces by `LinkedRoots.tangent_mem`.
Differentiating conjugation gives the adjoint action of $n$ by
`Lie.targetMapLinear_innerIso`, with the base point rewritten by
`Geometry.Building.constantPoint_eq_sectionsCoeffEquiv`. Applying the
inverse action proves $e\ne 0$. Preservation of brackets carries
`KostantRootMaps.binary_double` to $[[e,f],e]=e+e$.

Over an infinite field, `RootLift.binary` conjugates the homomorphism
from `KostantBinary` by $n$. Evaluating the conjugated maps at the base
point gives exactly its upper and lower coordinates, by
`VectorGroup.comp_conjugateMap`. On the diagonal, the normalizer formula
for torus points and the coroot identity of $N$ give the value of
$\alpha_i^\vee$. Finally the inverse upper and lower actions on a toral
vector $H$ of coordinate point $z$ add $t z(\alpha_i)e$ and
$-t z(\alpha_i)f$, respectively, by `KostantRootMaps.root_displacement`
applied to the transported maps.
