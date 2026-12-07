# Haar change of variables for the unipotent Lang map

On the chart unipotent subgroup \(U\), the Lang map for a torus element \(t\)
is \(u\mapsto t^{-1}u^{-1}tu\). For \(0\le d<n\), the height block
`chartSkewHeight c d` is the \(\mathbf Q_p\)-space of matrices \(X\) with
\(\theta X=-X\) whose entries vanish off the \((d+1)\)-st superdiagonal
\(j=i+d+1\). On it, the linear part of the Lang map in Cayley coordinates is
\(X\mapsto X-\operatorname{Ad}(t^{-1})X=X-t^{-1}Xt\) (`chartAdInv`).

The statement takes the Borel \(\sigma\)-algebra on \(U\). It asserts a left
Haar measure \(\mu\) on \(U\) with the following property for every torus
point \(t\). Suppose that for each \(d\) a \(\mathbf Q_p\)-linear automorphism
\(D_d\) of the height block \(d\) agrees with \(X\mapsto X-t^{-1}Xt\). Then the
Lang map is a homeomorphism \(e\) of \(U\), with \(t\,e(u)=u^{-1}tu\), and
\[
e_*\mu=\Bigl(\prod_d \bigl|\det_{\mathbf Q_p} D_d\bigr|_p\Bigr)^{-1}\mu .
\]
Here \(\bigl|\det D_d\bigr|_p\) is the factor by which multiplication by
\(\det D_d\) scales additive Haar measure on \(\mathbf Q_p\)
(`distribHaarChar`), and the product is `chartBlocksModulus c D`. The same
\(\mu\) serves for all \(t\).

The formula combines the height filtration and the determinant change of
variables for additive Haar measure. It is a chart form of Cartier's
integration formula (13) in §4.1 (printed p. 145), which is proved by
induction along a filtration of the unipotent radical whose successive
quotients are vector spaces, with the factor \(\Delta(m)\) of (12) built
from the action of \(m\) on these quotients. In the orbital comparison it
supplies the change of variables from \(u^{-1}tu\) to
\(t(t^{-1}u^{-1}tu)\), as in the proof of Lemma 4.1 (formula (17),
printed p. 146).

## Reference

P. Cartier, “Representations of p-adic groups: a survey,” in *Automorphic Forms, Representations and L-functions*, Proceedings of Symposia in Pure Mathematics 33, Part 1, 1979, §4.1, pp. 145–146.
