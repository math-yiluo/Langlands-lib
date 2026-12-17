# A geometric twist in positive degree

Let a commutative group scheme \(G\) of finite type act on a separated
scheme \(X\) of finite type over a finite field \(k\) of order \(q\).
Let \(\ell\) be a prime distinct from the characteristic of \(k\).
Write \(\sigma\) for geometric Frobenius on points and \(\Phi\) for the
base change of the \(q\)-power Frobenius morphism of \(X\).

`DegreeGeometricStatement` asserts that for all \(p\in G(\bar k)\)
and \(n>0\) the set on the left is finite and
\[
\#\{x\in X(\bar k)\mid p\cdot\sigma^n x=x\}
= \sum_i (-1)^i
\operatorname{Tr}\!\left(T_{p^{-1}}^*(\Phi^*)^n
  \mid H_c^i(X_{\bar k},\overline{\mathbf Q}_\ell)\right).
\]
The translation occurs once. The equivalent point equation is
\(\Phi^n(T_{p^{-1}}x)=x\), which explains the order of the factors
after pullback.

This is the individual translated count used for the component average
in the varying extension formula of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, p. 140, after Proposition 8.1.13. Apply the degree-one
formula `GeometricCountStatement` over a degree \(n\) extension \(E/k\).
After identifying algebraic closures over \(k\), the geometric points
and translations agree, and the model Frobenius of \(X_E\) becomes
\(\Phi^n\) since \(\#E=q^n\). Transport of proper pullbacks through
this identification is the comparison in `CompactConjugacyStatement`.
Functoriality as in `GeometricCompactStatement` then gives the indicated
operator on the original geometric cohomology. The statement allows
geometric \(p\) without any rationality condition over \(E\).
