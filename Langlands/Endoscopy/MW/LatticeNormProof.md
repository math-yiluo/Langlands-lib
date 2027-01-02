# Identifying the geometric norm and testing its root pullbacks

`latticeNorm` proves `LatticeNormStatement`. For the quotient torus of
Mœglin and Waldspurger, vol. 1, I.1.5, p. 9, apply
`TwistedTransferFactor.torusQuotient` to the given invariant lattice map.
Its defining equations give the pullback and invariance of the chosen
morphism. Two morphisms into the split target torus with that pullback
are equal since characters separate them. Substituting this pullback in
`pinnedWeyl` proves the asserted Weyl compatibility under the reflection
hypothesis.

For the implication used in I.1.7, p. 10, index the target root by the
root datum of its pinning. The sum of the source roots in any pinned
orbit lies in the integral span of the source roots by closure under
addition. Closure under integer multiples also gives twice that sum,
which accounts for both alternatives in `LatticeNorm.OrbitRoots`.
