# Split regular pairs in the Lie algebra of GL₂

Use `GeneralLinear.DualNumber.pointKernelLinearEquiv` to identify $2\times2$ matrices with the rational Lie algebra of the group scheme $\mathrm{GL}_2$ over a characteristic-zero nonarchimedean local field. Write $X=\operatorname{diag}(a,b)$ and $Z=\operatorname{diag}(c,d)$ with $a\ne b$ and $c\ne d$.

`SplitMatrixTestStatement` asserts existence of a [kernel](Analysis.md) for each unitary additive character and each given group Haar measure with the trace pairing $B(U,V)=\operatorname{tr}(UV)$. Each $X$ as above is regular semisimple, has rational Weyl order two and has half-discriminant $|a-b|_F$. Every such kernel with this pairing satisfies

$$
 \widehat i_{\mathrm{GL}_2}(X,Z)
 =\psi(ac+bd)+\psi(ad+bc).
$$

The two off-diagonal root spaces have eigenvalues $a-b$ and $b-a$ for $\operatorname{ad}X$. Their product gives the discriminant on the quotient by the diagonal Cartan. The predicted coefficient comes from descending the split orbital integral to this Cartan. The trace form pairs the upper and lower off-diagonal coordinates perfectly, so integrating the Fourier transform in the upper coordinate sets the lower coordinate to zero. This leaves the diagonal Fourier character. Summing over the two permutations compensates for the factor $1/2$ in the Cartan expansion. The regular points $X,Z$ have the same stabilizer and hence the same centralizer measure.

This explicit split case is derived from the normalizations in J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), I.6(2), pp. 45–46 and *Le lemme fondamental implique le transfert* (1997), §1.1, pp. 153–154. It concerns only split regular diagonal arguments.
