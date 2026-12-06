# Rational bounds for adelic Iwasawa coordinates

For a number field \(F\), write \(g=bk\) in the standard Iwasawa decomposition
of \(\mathrm{GL}_r(\mathbb A_F)\). The coordinate `iwasawaLog F r g j` is the
real logarithm of the normalized idele norm of \(b_{jj}\). For rational \(g\)
the sum of all the coordinates is zero, and there is a uniform upper bound
for their sums over the indices strictly below \(i\), for every \(i\).

For a bottom row set \(S=\{j:j\ge i\}\), invertibility of a rational matrix
\(\gamma\) gives a nonzero minor \(m\) with rows \(S\). The Cauchy–Binet
formula and upper triangularity show that the corresponding minor of
\(\gamma=bk\) equals the minor of \(k\) multiplied by
\(t=\prod_{j\in S} b_{jj}\). In particular that minor of \(k\) is the value
of the idele \(m/t\). Its local norms are at most one at finite places because
the compact factor has integral entries. At the infinite places, continuity
of the minor and compactness give one bound for all the minors. The product
formula identifies the full norm of \(m/t\) with the inverse full norm of
\(t\). This gives `exists_rational_iwasawaTailInv_le`.

The determinant of \(b\) is the product of its diagonal entries. The
determinant norm is trivial on the compact factor and on rational matrices.
The product of the norms below \(i\) is therefore the inverse product over
the bottom row set \(S\). Taking real logarithms gives
`exists_rational_iwasawaPrefixLog_le`.

The bottom minors are coordinates of the rational exterior powers used in
the rational lower bound in the Eisenstein convergence argument of Godement,
*Introduction à la théorie de Langlands*, §3, Theorem 3.
[Séminaire Bourbaki, exposé 321](https://www.numdam.org/article/SB_1966-1968__10__115_0.pdf)
