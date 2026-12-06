# Counting rational Borel cosets in adelic Iwasawa bands

Fix a number field \(F\), a degree \(r\), and a radius \(R\).
Let \(d=(d_j)\) be a tuple of ideles. Consider a finite family
\((\gamma_i)_i\) of matrices in \(\mathrm{GL}_r(F)\) representing
pairwise distinct classes \(B(F)\gamma_i\) in
\(B(F)\backslash\mathrm{GL}_r(F)\). Suppose the \(j\)-th logarithmic Iwasawa
coordinate of every \(\gamma_i\) differs from \(\log|d_j|_{\mathbb A_F}\)
by at most \(R\). The theorem `adelicBorelBandCounting` bounds the
cardinality of the family by \(C\delta_B(d)^{-1}\), where \(C\) is
finite and depends only on \(F,r,R\). Here \(\delta_B\) is the
positive-root modulus of the adelic upper triangular subgroup.

The proof applies `compactFactorizationHaarPacking` to the discrete
principal image of \(\mathrm{GL}_r(F)\) and the standard Iwasawa
factorization. The compact thickening in that theorem changes each
logarithmic coordinate by a bounded amount. This follows by writing
\(\gamma_i=b_i k_i\) and bounding the coordinate of \(k_i x\) for the
compact factor \(k_i\) and a thickening element \(x\).
If \(q\) is a Borel coordinate of a thickened matrix, then
\(q\operatorname{diag}(d)^{-1}\) therefore has its diagonal norms in a
fixed positive interval. The compact band reduction places it in
one compact set \(W\) after left multiplication by \(B(F)\).
The packing theorem bounds the count using the Haar measure of
\(W\operatorname{diag}(d)\). Right translation scales this measure
by \(\delta_B(d)^{-1}\), yielding the claimed bound.
