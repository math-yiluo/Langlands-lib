# The covering torus in simple coordinates

This is a derived root datum calculation for comparing the normalizer frames in the normalization problem of Mœglin–Waldspurger I.6.3 (13), p. 164. The two applications use different scalar groups. For geometric and complex points one needs to lift adjoint elements. For logarithms one needs the fundamental weight characters.

For a base of the flipped root datum, `simplePairing` is the integer matrix with entries $\langle\alpha_i,\alpha_j^\vee\rangle$. To prove its determinant is nonzero, form the linear combination of simple coroots given by a vector in the kernel. Every simple root kills that combination. Spanning extends the vanishing to all roots, placing the combination in the kernel of the canonical form on the coroot space. Disjointness of that kernel and the coroot span forces vanishing, and the simple coroots are independent. Only the spans matter, so the argument allows a reductive datum with central directions.

`matrixPower` acts on scalar tuples by products of integer powers. Matrix multiplication gives composition by exchanging the two products. On simple coroot products the projection followed by simple root evaluation is exactly this action. Simple root values determine the whole adjoint point since they determine the homomorphism on the root lattice.

* For divisible scalars, choose determinant roots of those values and apply the adjugate. Multiplication of the matrix by the adjugate proves `Cover.surjective_of_divisible`. For units of an algebraically closed field, `Cover.surjective_units` supplies the roots, using inversion for negative exponents.
* For torsion-free scalars, apply the adjugate on the other side and cancel the nonzero determinant power to prove injectivity of the simple coroot product. Surjectivity comes from the cover generators as in `DiagramSimplePeriods`. Coordinates of the inverse give `Cover.weights`.
