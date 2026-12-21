# The κ-orbital integral of the Lie lattice

This module specializes Ngô, *Le lemme fondamental pour les algèbres de Lie*, Definition 1.7.1, p. 16, to the unit test of Theorem 1.11.1, pp. 21–22. It uses the same `ReductiveLieOrbit` as the stable integral. This supplies the local field, reductive group with integral model, adjoint action, a rational base point $x$, an isomorphism of the commutative group $J$ with its stabilizer, a geometric coefficient field $L$ with Galois action and a finite set of rational classes in the geometric orbit.

`lieOrbitWeight` takes a character $\chi$ on the locally constant first cohomology of $J(L)$. The isomorphism from $J(L)$ to the geometric stabilizer intertwines Galois conjugation. Apply its inverse on cohomology before evaluating $\chi$. In `kappaLieIntegral` the summand for a transporter $g$ thus uses
$$
 \chi\bigl([\,\sigma\mapsto g^{-1}\sigma(g)\,]\bigr)
 \int_{I_{g\cdot x}(F)\backslash G(F)}
    1_{\mathfrak g(\mathcal O_F)}\bigl(h^{-1}\cdot(g\cdot x)\bigr)\,d\dot h .
$$
The integral is `classIntegral` with `lieUnitSet`, and the sum is `kappaOrbitalIntegral`. The group measure gives the integral subgroup volume one. The centralizer measure is the specified Haar measure $dt$ transported to each stabilizer by conjugation. The use of this definition for endoscopy requires the Kostant base point and the character attached to the endoscopic parameter by local duality. The construction here works for any such orbit and any cohomology character.

`KappaLieIntegralStatement` asserts `KappaLieComparison` for every such orbit with affine locally finite type $J$ and every $dt$. The trivial character gives `ReductiveLieOrbit.orbital`. Replacing the chosen family of representatives and quotient measures by any family normalized with the same group and stabilizer measures gives the same weighted sum for each $\chi$.
