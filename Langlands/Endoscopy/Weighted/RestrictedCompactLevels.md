# A common finite set for stabilizer quotients

Consider a family of local orbit lists with commutative centralizers as in
`RestrictedOrbits`. Write $K_i$ for chosen subgroups of the centralizers.
Suppose every local stabilizer is contained in $K_i$ with finite index and
that, at almost every place, $K_i$ maps into the Frobenius-fixed integral
subgroup of the ambient group.

For a given centralizer and twist, assume the type of matching restricted
tuples is finite. `OrbitFamily.exists_levels` gives one finite set of places
outside which the local stabilizers equal $K_i$ for all matching tuples.
Every enlargement satisfies the level conditions of `GeometricDegreeCut`.

## Proof

For a local coset represented by an integral $y$, let $g$ be an integral
fixed element commuting with $y\phi(y)^{-1}$. Then $y^{-1}gy$ is integral
and

$$
\phi(y^{-1}gy)=\phi(y)^{-1}g\phi(y)=y^{-1}gy.
$$

The second equality is the commutation relation. Hence $g$ fixes the
coset. In the orbit list the defect is the image of the local twist,
so it commutes with the entire image of the commutative centralizer. This
proves `fixed_le_level`.

Each restricted tuple has integral representatives at almost every place.
By finiteness we may intersect these cofinite sets for all matching tuples,
then intersect with the cofinite set supplied for the $K_i$. At every
remaining place the preceding argument gives the reverse inclusion of
$K_i$ in each stabilizer. Taking the finite complement proves the claim.

## Local labels

For any specified bijections of local labels with compact stabilizer
quotients, `labelEquiv` composes their product over the exceptional places
with the inverse of `OrbitFamily.levelEquiv`. This identifies the product
of labels with the full adelic compact quotient. `hitEquiv` applies the
local bijections over the matching tuples and accepted degrees in a
truncation, keeping both the tuple and degree unchanged.
