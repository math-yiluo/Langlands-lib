# Coarse count on a measured Levi block

This calculation combines the Fourier projection of `TwistedClassMass` with the face integral of `TruncatedFace`. It is conditional on a twisted class spectrum, and makes the normalizations in the consequent explicit.

`HeightBlock.MeasurableData` requires the density and every height to be measurable in each class. Taking products preserves this condition by multiplication of densities and addition of heights.

Fix an admissible block, a face $Q$ with space $L$, a countable group acting measurably and preserving volume on $a\cap L^\perp$, and a fundamental domain $D$ of positive finite volume. Let $i$ label the classes by elements of a finite abelian group $S$ of order $n$, and let $\chi$ be a character of $S$. Write $w_c(\xi)$ for `truncatedFace` with the original density. Given $b,q,r$, define the mass used for the twisted sums by
$$m_c(\xi)=\chi(-i(c))\,b q^r w_c(\xi).$$
This convention allows $w_c$ to include the character factor $\chi(i(c))$ in the block density.

`HeightBlock.count_of_truncated` assumes `MeasurableData` and that for almost every $\xi$ in $D$ the twisted sums for $m_c(\xi)$ have a common $\chi$-coefficient $z$ in the sense of `ClassSpectrum`. Admissibility gives s-finiteness and face integrability, so `integral_truncatedFace` proves integrability of each mass and evaluates its integral. Fourier projection contributes $\chi(i(c))$, which cancels $\chi(-i(c))$ class by class. Consequently `ClassSpectrum.count` gives
$$z=\frac{b}{\operatorname{vol}(D)}\frac{q^r}{n}\,\operatorname{faceValue}(L,Q).$$
For `LeviBlock.count_of_truncated` the face value becomes the prescribed value at the chosen Levi by face descent. No geometric interpretation of the spectra is required in this calculation.
