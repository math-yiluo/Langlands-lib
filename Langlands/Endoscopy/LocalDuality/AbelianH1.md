# Change of coefficients and the abelian group on locally constant classes

The constructions use the left cocycles of `TwistedConjugacy` and the
subtype `StableOrbit.LocallyConstantH1`. They give the group operations
needed for the torus side of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §1.6.1, and change of coefficients for maps such as the
stabilizer inclusion in §1.6.4.

For a group \(\Gamma\) acting on groups \(G,H\) by automorphisms and an
equivariant homomorphism \(f:G\to H\), `mapCocycle` applies \(f\) to
each value. If \(z'_\sigma=a^{-1}z_\sigma\,\sigma(a)\), the image
representatives are related by \(f(a)\), so `mapH1` descends to
cohomology. Given a topology on \(\Gamma\), `lcClass` forms the class
of a locally constant cocycle. Composing a locally constant representative
with \(f\) gives a locally constant representative for `mapContinuousH1`.
This definition permits noncommutative targets.

For commutative \(G\), `mulCocycle` and `invCocycle` use pointwise
multiplication and inversion. Changes of representatives by \(a,b\)
induce a change by \(ab\) for the product and by \(a^{-1}\) for the
inverse of the first cocycle. Thus both operations descend. The group
laws in `h1CommGroup` follow on representatives from the coefficient
group laws, with the class of the constant unit as identity.

`continuousSubgroup` consists of classes admitting a locally constant
representative. Such representatives are closed under the same operations,
so the subgroup gives `continuousH1CommGroup` on the existing subtype.
When \(H\) is also commutative, `mapContinuousH1Hom` packages the change
of coefficients as a homomorphism by checking preservation of the unit
and multiplication on representatives. The construction uses only local
constancy of the selected representatives and imposes no continuity
hypothesis on the action.
