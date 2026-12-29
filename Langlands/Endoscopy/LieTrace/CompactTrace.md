# Lie trace pairing on a compact quotient

`CompactTraceStatement` is a compact quotient case of the Fourier identity in J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), V.1–V.4, pp. 61–64. It uses the product of orbital integrals and keeps the volume factors explicit. The statement uses the whole quotient as the integration region in [TruncatedWeyl](TruncatedWeyl.md).

Let $G$ be connected reductive over a nonarchimedean local field of characteristic zero, with the pairing and coherent orbit measures of a Lie kernel $P$ and a normalization $N$. Let $A$ be any closed subgroup acting trivially on the Lie algebra such that $A\backslash G$ is compact. Equip it with Haar and quotient measures compatible with the fixed ambient Haar measure. For regular semisimple $X$, put $T=G_X$ and write $v_A,v_T$ for the respective masses of $A\backslash G,T\backslash G$. They are finite and strictly positive.

For two locally constant compactly supported tests the term `compactTracePair` is zero off the regular semisimple locus and elsewhere is

$$\frac{N.b(X)}{N.a}\frac{v_A}{v_T}\,J(X,f)J(X,f').$$

Here $J$ includes the square root of the absolute Lie discriminant. The exponential measure ratio comes from Weyl integration with self-dual additive measures. The second ratio converts the integral in the compact quotient variable to an integral on the orbit. In particular, changing the compatible torus Haar measure by a positive multiple changes the two orbital measures inversely, with compensation from both ratios.

`compactTrace` sums the Cartan integrals of these terms with inverse rational Weyl orders. Each integral converges absolutely. The sum equals the integral of the adjoint kernel over $A\backslash G$, is symmetric in its tests, and satisfies

$$\operatorname{compactTrace}(f,\widehat{f'})=\operatorname{compactTrace}(\widehat f,f').$$

The formula applies in particular to a torus with $A=G$. All hypotheses about the pairing, measures, normalization and Cartans remain in force.
