# The normalized spherical section on the rectangular block-swap domain

Over a nonarchimedean local field, `blockSwapSphericalSection` evaluates
the normalized unramified Borel section at \(w_{\mathrm{block}} u'(X)\).
The source blocks have sizes \(a\) and \(b+1\), and the matrix \(X\) has
size \((b+1)\times a\). The right compact invariance of the section gives
invariance under entrywise integral translations of \(X\).

Suppose the inducing parameters are \(z_i\) and
\(\lvert z_i/z_j\rvert<1\) whenever \(i\) belongs to the first block and
\(j\) to the second. The block permutation reverses exactly those
positive roots. The comparison with the complex Iwasawa spherical
function then proves absolute convergence for additive Haar on the
matrix entries. With the integer ring of additive Haar volume one,
`integral_blockSwapSphericalSection` evaluates the integral as
\[
\prod_{\substack{i\ \mathrm{in\ the\ first\ block}\\
                j\ \mathrm{in\ the\ second\ block}}}
\frac{1-q^{-1}z_i/z_j}{1-z_i/z_j},
\]
where \(q\) is the residue field cardinality. The proof transports the
normalized principal-series formula to matrices and reindexes the
product using the pairs of indices across the source block boundary.

The normalization is the local unramified normalization in
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.1, pp. 606–607.
The integration coordinates are those of Shahidi, *Fourier transforms
of intertwining operators and Plancherel measures for GL(n)*, §0,
pp. 71–72, equations (0.1)–(0.3).
