# Reflection and the tensor weight at a compact wall point

For inverse Weyl indexing, `wallShiftWeight` restricts the translate of the
target parameter minus the seed parameter to the real Cartan. By
`IsUniqueWallShift` this is precisely the weight at the selected basis index.
Any other index with that same weight would give the same shifted character,
so the fiber contains only the selected index.

`splitWallReflection` sends $x$ to $x-\operatorname{Re}(\alpha(x)) H_\alpha$.
The coroot normalization makes this map involutive. The inverse Weyl action
in `RealCartanWallOrbit` shows that taking the reflected partner composes the
selected weight with this map.

`wallShiftFactor_partner` assumes a compact rank-one wall point $b$, a real
root triple for a theta-stable Cartan, and a finite tensor representation
with a weight basis and unique shift. The reflection representative fixes
$b$ by `reflectionRepresentative_conj_eq_of_adjoint_positive_eq`, since the
root character is one there. Its adjoint action reflects the Cartan.
Consequently the finite trace on $b\exp(x)$ is unchanged by reflecting $x$.
Expand both traces in the given basis. The coefficient at each index is the
diagonal entry of the action of $b$. To compare these entries, put the two
weight families on a disjoint union and apply
`schmidCartanWallExpansion_fiber_sum_eq_of_eqOn`. At the selected weight the
two fibers are singletons by unique shift and surjectivity of the reflection.
This proves equality of the factors even if other weights have multiplicity.

Thus `splitWallCoefficient_mul_wallShiftFactor` moves the factor inside the
compact coefficient difference of `TranslatedSplitWall`. The test for a
negative normal rate stays unchanged.
