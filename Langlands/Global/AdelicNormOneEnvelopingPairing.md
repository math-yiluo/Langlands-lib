# Formal adjunction on the norm-one rational quotient

`Langlands.Global.AdelicGroupPoints.normOneEnvelopingPairing` gives the formal adjunction identity on the actual norm-one quotient at a fixed central shift. The real Lie algebra acts through a Lie homomorphism into the ambient archimedean tangent directions annihilated by every rational logarithmic character differential. The conclusion holds for two finite-level smooth rational-invariant adelic functions when all products of their paired enveloping translates are integrable.

The proof writes the pairing of the two translated functions as \(B(u,v)\), with \(u,v\) in the complex enveloping algebra. Integration gives linearity in \(u\) and conjugate linearity in \(v\). Operators \(z\) satisfying \(B(zu,v)=B(u,z^*v)\) for all \(u,v\) form a complex subalgebra. Closure under products uses the reversal of order in `envelopingFormalAdjoint`. The actual directional identity places every real Lie generator in this subalgebra. Their complex span contains the complex Lie generators, and those generate the enveloping algebra. Taking \(u=v=1\) yields the stated identity.

This is the operator adjunction step used in Delorme's proof of orthogonality for Eisenstein series induced from a proper parabolic. [Delorme, *On the spectral theorem of Langlands*, §4, (4.6)](https://doi.org/10.1016/j.aim.2023.109107).

`normOneEnvelopingPairing_of_generators` gives the algebra-generation step for an action whose real generators satisfy the skew-adjoint identity on every pair of translates.
