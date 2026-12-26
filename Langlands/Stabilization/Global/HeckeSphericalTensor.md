# Occurrence of local factors at a spherical level

Arthur, *The Endoscopic Classification of Representations*, §3.5, p. 161,
uses tensor products of irreducible representations at the places in
$S$ and a unit away from $S$. `HeckeSphericalTensorStatement` is a derived
criterion for the Hilbert space realization `TestAction.PureTensors` used in
`HeckePureTensorsStatement`.

Fix product data with trivial central subgroup. Write $K$ for
`unitSubgroup`, the intersection of the kernel of projection to $S$ with
`integralOff`, which imposes the given finite levels off $S$. Its underlying
set is `outsideUnits`. Use the specified topological group isomorphism on
the displayed product to define insertion $i$ into the adelic group.

Suppose the global action $R$ and the displayed actions $P_v$ preserve
inner products and are topologically irreducible. For the underlying
algebraic representation `R.algebraic`, require a spherical character on
the whole space for $K$ and the away kernel, in the sense of
`TwistedDiscrete.HasSphericalCharacter`. Thus each finite sum over the
left cosets in a double coset $KgK$, with $g$ in that kernel, acts by a
scalar on the $K$-fixed vectors. `OccursAt` assumes a nonzero continuous
multilinear map from the local spaces into the global space, taking
values in the fixed vectors and intertwining the displayed product via $i$.

Assuming `HeckeOutsideHaarStatement`, the conclusion is the existence of
such a realization with dense linear span in the fixed vectors and inner
product equal to the product of the local inner products. The criterion
comes from applying the unitary commutant theorem in each variable and
using double coset sums to test orthogonality to global translates. The
occurrence and the spherical character are hypotheses. The statement
does not assert a classification of the local factors.
