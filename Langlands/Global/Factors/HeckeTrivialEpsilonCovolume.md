# The trivial Hecke epsilon factor and the integer-lattice covolume

`HeckeTrivialEpsilonCovolumeStatement` concerns an additive character of the
adèles of a number field \(K\) that is trivial on the diagonal copy of \(K\).
Its hypotheses specify the character's local components, with finite self-dual
Haar measures and nonzero archimedean scales. For a finite set \(S\) of finite
places containing the support of the additive conductor, `trivialHeckeEpsilon`
multiplies the epsilon factors of the trivial Hecke character at \(S\) and at
every infinite place. The statement evaluates this product at \(s=0\) as
\[
2^{r_2}\operatorname{covol}(\operatorname{idealLattice}(\operatorname{latticeIdeal}(0))).
\]
Here \(r_2\) is the number of complex places. The zero divisor gives the
integer lattice in the mixed real and complex space. The factor \(2^{r_2}\)
changes its ordinary Lebesgue covolume to the covolume for \(dx\) at real
places and \(2\,dx\,dy\) at complex places.

`finiteEpsilon_trivial_zero_mul_latticeMass` expands the unramified
`PadicAbelian.epsilonAt` at zero. If \(k\) is the additive conductor, the
formula gives the self-dual mass of the valuation lattice \(L(k)\), by
`Hecke.latticeMass_eq`. The mass of \(L(0)\) is its inverse by
`Hecke.latticeMass_mul_dual`. The real and complex epsilon formulas at zero
give the inverse of \(\sqrt{|a_{\mathbb R}|}\) and \(|a_{\mathbb C}|\),
respectively, for the supplied character scales.

`heckeTrivialEpsilonCovolume` multiplies these local identities. It applies
`Hecke.mixedGaussianConst_mul_covolume_mul_prod_latticeMass` using
`additiveProductFormula_of_global` and the zero lattice divisor. This
normalization identity shows that multiplying the displayed covolume by the
product of the finite lattice masses and archimedean scales also gives one.
The proof cancels that product, whose nonvanishing follows from the same
normalization identity.
