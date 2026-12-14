# Recovering normalized radical integrals from spherical eigenvalues

For two spherical models $M,N$ of the same rank over the same local field, `NormalizedRadicalComparison` asserts equality, for every lattice point $b$, of the integrals

$$
 D_M(b)\int_R \phi(t_M(b)n_M(r(y)))\,d\mu(y)
 \quad\text{and}\quad
 D_N(b)\int_R \psi(t_N(b)n_N(r(y)))\,d\mu(y).
$$

Here $D$ denotes `latticeModulus` and $r$ maps the measure space to the upper unipotent group. The theorem `latticeModulus_eq_halfModulus` identifies $D_M(b)$ with the half modulus of the diagonal with entries $\varpi^{M.n\,b_i}$ when the uniformizer has order one. Squaring both sides turns the product over positive roots into the signed degree of $b$. This extends the calculation of `latticeModulus_dominant` to arbitrary exponents.

The comparison follows in `normalizedRadicalComparison` from equality of spherical eigenvalues at parameters $zD_M,zD_N$ for all lattice characters $z$ with the common prescribed central value. The hypotheses require spherical functions with finite quotient support and measurable inverse images of integral unipotent cosets of measure one. The proof uses `radicalExpansion` with last exponent fixed to that of $b$. At exponent $b$ the integrand is a finite sum of constant multiples of coset indicators by the coset criterion `radical_mk_eq_iff` and right invariance. Its integral times $D_M(b)$ is the coefficient of $z(b)$, and likewise on the other side. Apply `SphericalLattice.sum_fiber_eq_zero` to the difference over a disjoint sum of indexing sets. Fixing the last exponent makes normalization injective there, and the common nonzero central factor cancels.

For normalized Cartan functions, `normalizedRadicalComparison_of_recursion` obtains this eigenvalue identity directly from `permAverage_eq_of_recursion` and `eigenvalue_eq_of_perm`, retaining the same parameter $z$ on both sides. It assumes the spherical recursions, common central value and uniformizer of order one, degree one for the first model, and compact open integral images in both topological groups. This deduction from the permutation recursion supplies the comparison without selecting an eigencharacter separately for each function.
