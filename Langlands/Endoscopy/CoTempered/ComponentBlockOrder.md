# Artin orders for the blocks in the scalar equation

`ComponentBlockOrderStatement` gives a spectral formula for the order entering the sign in AGIKMS, Lemma 1.7.3 and the scalar comparison in §7. It is a consequence of the Euler determinant for the Artin factor and the decomposition used in `BlockGamma`.

Let $q$ be the residue cardinality for the extension over which the Artin factor is taken. For any nonarchimedean L-parameter $\phi$, `weilSpectrum` records the roots of the characteristic polynomial of geometric Frobenius on the inertia-fixed monodromy kernel, with multiplicity. Then

$$
  \operatorname{artinOrder}(\phi) = -\operatorname{mult}_{q}(\operatorname{weilSpectrum}(\phi)).
$$

Suppose a reindexing and a change of basis present $\phi$ as a sum of blocks $\tau_i |\cdot|^{c_i/2}\boxtimes S_{d_i}$, where each $\tau_i$ has trivial Deligne action, $c_i$ is an integer and $d_i$ is positive. The same order is

$$
 -\sum_i \operatorname{mult}_{(\sqrt q)^{c_i+d_i+1}}
    (\operatorname{weilSpectrum}(\tau_i)).
$$

These are signed orders at one. The negative sign counts poles of the reciprocal determinant. Both formulas allow repeated eigenvalues and require no unitarity hypothesis.
