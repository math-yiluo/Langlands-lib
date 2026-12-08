# Borel parameters and sums for the Kazhdan–Patterson cover

In the standard parabolic family of \(\mathrm{GL}_r\) over a number field, the
shape with \(r\) singleton blocks gives the upper triangular Borel \(B\).
`kpBorelParameter` sends \((\nu_i)\) to the complexified rational character
\(\sum_i \nu_i\otimes\chi_i\), where \(\chi_i\) is the determinant of the
\(i\)-th singleton block.

`heightPower_kpBorelParameter` evaluates this parameter on an Iwasawa
factorization with diagonal ideles \(t_i\). The determinant of the
\(1\times1\) Levi block is \(t_i\), so the logarithmic height at \(\chi_i\)
is \(\log |t_i|_{\mathbb A}\) by `height_blockCharacter`. Exponentiating the
pairing gives the product \(\prod_i |t_i|_{\mathbb A}^{\nu_i}\), hence
`parameterTwist_kpBorelParameter` identifies the two twists of a section.

`eisensteinSeries_kpBorelParameter` applies this equality term by term under
`parabolicCosetsEquiv`. The original section is invariant under the lifted
rational Borel, and the rational lift projects to the diagonal embedding of
\(\mathrm{GL}_r(K)\) into \(\mathrm{GL}_r(\mathbb A)\). The product formula
gives left rational Borel invariance for the height, so
`genuineEisensteinSeries_term_eq` allows any representative of each coset.
The equality concerns the unconditional sums used in the two definitions.

Kazhdan–Patterson, *Metaplectic forms*, §II.1, p. 108, indexes the twists of a
fixed inducing quasicharacter by the complex span of the roots. In diagonal
coordinates this is \(\sum_i \nu_i=0\), by the descriptions of the roots and
their span on pp. 39 and 57. Page 109 gives the covered Borel coset sum.
The comparison here uses the full diagonal parameter space of Bernstein–Lapid,
*On the meromorphic continuation of Eisenstein series*, §§2.1–2.2,
pp. 190–191. For positive rank the common-coordinate vector \((z,\ldots,z)\)
acts by the determinant-norm twist \(|\det|_{\mathbb A}^{z}\).
For the construction on finite central coverings see
Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein Series*, §II.1.5,
pp. 85–86.
