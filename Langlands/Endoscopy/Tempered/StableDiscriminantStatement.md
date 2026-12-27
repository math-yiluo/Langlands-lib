# Discriminants of a rational exponential and its stable class

Let \(G\) be connected reductive, affine and locally of finite type over
a nonarchimedean local field \(F\) of characteristic zero. Suppose that
\(X\in\mathfrak g(F)\) and \(g\in G(F)\) form an `IsLieExponential`
pair, so the exponential series in every finite dimensional matrix
representation converges to the image of \(g\).

`Langlands.Endoscopy.Tempered.StableDiscriminantStatement` asserts
\[
  \ker(1-\operatorname{Ad}(g))=\ker(\operatorname{ad}(X)).
\]
Every rational \(h\) conjugate to \(g\) over \(F^{\mathrm{sep}}\) is
topologically unipotent and satisfies
\[
  |D_G(h)|_F^{1/2}=|D_{\mathfrak g}(X)|_F^{1/2}.
\]
The two determinants use \(1-\operatorname{Ad}(h)\) and
\(\operatorname{ad}(X)\) on the respective quotients by their kernels.
The absolute value is residue normalized. No regularity or lower bound
on the residue characteristic is required.

This specialization of `Weighted.JordanDiscriminantStatement` to the
identity semisimple component and extension to the full stable class
supplies the discriminant comparison for stable orbital rows in the
transfer argument for AGIKMS, Appendix D.4, pp. 188–189.
