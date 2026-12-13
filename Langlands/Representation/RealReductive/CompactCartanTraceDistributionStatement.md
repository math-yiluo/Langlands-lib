# The compact character distribution on an exponential slice

`CompactCartanTraceDistributionStatement` concerns a connected real reductive group with a compact Cartan subalgebra $\mathfrak t$, a positive system $P$ with compact part $C$, and an irreducible unitary Hilbert representation with a supplied Harish-Chandra action. Let $\Theta$ be any regular character function for the trivial split character and any Haar measure on $^0G$. Write $\theta(X)=\Theta(\exp X)$, expressed by comparison with every lift of $\exp X$ to $^0G$. A compact Cartan forces the split component to be trivial.

On the dominant analytically integral weights take the dimensions of the highest spaces for $C$. Let $m$ be any extension to all forms that vanishes off the character lattice and transforms by the determinant under $\nu\mapsto w(\nu+\rho_C)-\rho_C$. For any additive Haar measure on $\mathfrak t$ and any continuous compactly supported $f$ supported over the regular set, the assertion is

$$
\sum_\nu m(\nu)\int f(X)e^{\nu(X)}\,dX
=\int f(X)\theta(X)\prod_{\alpha\in C}(1-e^{-\alpha(X)})\,dX
$$

whenever the family of terms on the left is absolutely summable.

This is a derived formulation of the compact trace comparison of Knapp, *Representation Theory of Semisimple Groups* (1986), pp. 437–438, (12.20) and Lemma 12.8, and the compact Weyl character calculation of Wallach, *Real Reductive Groups I* (1988), §8.2.2, p. 295 and §8.7.2, pp. 323–325, especially (4)–(7). The single denominator here comes from multiplying each compact irreducible character by the negative-root product. Its exponents are $w(\nu+\rho_C)-\rho_C$, so no character for $\rho_C$ alone is needed. The test is directly on the exponential slice. There is no integration over conjugacy classes and hence no division by the Weyl group order.

One route to the continuous-test version is to smooth on the group by a positive approximate identity of mass one and average over compact conjugations. Each finite irreducible compact summand then contributes its character multiplied by a scalar of modulus at most one tending to one. The compact Weyl formula and absolute summability permit passage to the limit after testing. The regular trace identity gives the other limit by continuity on the regular set. This statement makes no pointwise convergence assertion for the compact character expansion.
