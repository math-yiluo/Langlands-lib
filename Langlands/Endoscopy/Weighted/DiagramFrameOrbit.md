# The Lie orbit inside the twisted connected centralizer

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3, p. 151 and §5.4, p. 152, the class at $y\eta y^{-1}$ is a rational part of a geometric Lie orbit. This module realizes it in the Lie algebra of the actual connected centralizer over the base field. The construction applies at every rebase, without an integral position requirement.

`DiagramFrameOrbit.differential` differentiates a square over the extension field in which the ambient arrow is inner conjugation. The kernel comparison for dual numbers identifies its differential with the geometric adjoint action. For smooth closed subgroups with conjugate images on geometric points, `lift` uses equality of their subgroup functors after conjugation to produce the isomorphism in this square. Monicity gives uniqueness of the resulting tangent vector.

For a frame parameter `A`, `initial` sends the inverse image of the logarithm under the fixed-to-quotient differential into the neutral centralizer using its maximal torus. `initial_image` identifies its ambient image with $Z_0$. `exists_vector` applies the preceding lift to the conjugate subgroup determined by a rebase `R` at $y$. Thus `vectorAt` is the unique geometric vector whose image is $y\cdot Z_0$.

`orbitAt` consists of rational vectors carried to `vectorAt` by a geometric point of the rebased connected centralizer. `orbit_bijOn` applies `descentLeviTransport` to the singleton geometric vector and a selection of rational orbit representatives. It proves that the actual differential followed by scalar extension identifies this set with `transportedClass` of the original neutral orbit. Neither the individual vector `vectorAt` nor an element of its orbit is assumed rational.
