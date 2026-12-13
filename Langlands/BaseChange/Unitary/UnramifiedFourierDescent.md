# Descent of equivariant Laurent endomorphisms

Consider a Laurent family $E$ on the fixed space in the compact realization. Assume that intertwining along each Weyl arrow carries both a section and its image under $E$ to another such pair and preserves standard spherical vectors. For each $g$ the functional obtained by evaluating $E$ at $g$ is Laurent. Realize it at the identity by one group algebra element $c$ using `UnramifiedFourierRows`.

For a fixed flat section $f$ form the difference of the translate by $g$ of $Ef$ and the action of $c$ on $f$. After every Weyl intertwiner this difference vanishes at the identity by the same realization at the translated parameter. For free orbits `free_test` and the Jacquet dimension bound put this difference in the unipotent relations. It has a common open level and Laurent evaluations, so `unramifiedJacquetSpecialization` gives membership at the reference parameter as well.

Apply `Jacquet.semisimpleDensity` to the tuple of basis vectors and their desired images. Evaluation at the identity is unipotent invariant, and all its translates separate vectors by Iwasawa decomposition. The preceding calculation for each $g$ gives the simultaneous congruences needed for density. The resulting single group algebra element acts as desired on the basis, hence on the entire fixed space.

This internal argument is part of the algebraic Fourier image reduction motivated by Silberger, *Introduction to Harmonic Analysis on Reductive p-adic Groups* (1979), §5.5.3, pp. 347–349.
