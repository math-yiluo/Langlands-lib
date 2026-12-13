# Central characters on scalar powers

This module gives algebraic details of the compatibility of central characters used in Zou, *Local metaplectic correspondence and applications*, equation (3.1).

For a cocycle with the prescribed torus restriction, `exists_kpScalarPowerHom` makes $z\mapsto s(z^n I)$ a homomorphism into the center. Indeed the cocycle on two such diagonal matrices is trivial by bimultiplicativity and the exponent of the coefficient group. `twistedSteinberg_torusLaw` obtains the required restriction from the Steinberg diagonal formula, skew symmetry of the Hilbert pairing and the determinant twist. The normalized section gives the identity when $z^n=1$.

Conversely suppose the rank is positive and the linear character $ω$ is trivial on $μ_n$. Map $(a,z)$ to $\iota(a)s(z^n I)$ in the center. Projection and injectivity of the scalar embedding show that a kernel element satisfies $z^n=1$, hence also $a=1$. Therefore $(a,z)\mapsto ε(a)ω(z)$ is trivial on the kernel. `exists_complexCharacter_of_ker_le` first factors this character through the image and then extends it to the commutative target by `CommutatorTwistModel.exists_extend_character`. Restricting to the two factors gives the two asserted values in `exists_kpCompatibleCentralCharacter`.
