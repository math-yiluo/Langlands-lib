# Bounding the right types of a representative

In the compact type problem of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4, pp. 461–462, the representatives must have bounded types on both sides. Delorme–Mezo, *A twisted invariant Paley–Wiener theorem for real reductive groups*, §7, pp. 365–367, use separate left and right types in the interpolation step. `RightTypesStatement` gives an algebraic way to obtain a uniform right bound when one already has a left bound and right finiteness.

Let $A$ be a test space stable under left and right translation by its maximal compact subgroup $K$ (`Tests.TranslationStable`). Take a multiplicative map $\chi:K\to\mathbb C$ and a finite set $\Omega$ of compact types. There exists a finite set $\Lambda$ of compact types with the following property for **every** linear transform $\Phi$ of tests into complex functions on an arbitrary set satisfying `Tests.Covariant`, that is,

$$
 \Phi(L(k)R(k)f)=\chi(k)\Phi(f),\qquad
 L(k)R(k)f(\gamma)=f(k^{-1}\gamma k).
$$

For every test with left types in $\Omega$ and finite-dimensional right translate span, some test with left types in $\Omega$ and right types in $\Lambda$ has the same transform. Thus $\Omega\cup\Lambda$ bounds both sides of the new representative. The value of $\chi$ encodes the covariance convention. For twisted traces transforming under this pullback by $\omega(k^{-1})$, take $\chi(k)=\omega(k^{-1})$.

No continuity of the transform or of $\chi$ is required. The assertion retains the hypothesis that the original test is right finite.
