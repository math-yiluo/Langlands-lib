# Convolution and the normalized Satake transform

Let \(J\) be a subgroup of the chart's similitude points over a coefficient field \(S\) embedded in \(\overline{\mathbb Q}_p\). Suppose `IwasawaExponents` supplies a unique cocharacter \(a\) for each coset \(tuJ\), where \(t\) is the diagonal point with cocharacter \(a\) evaluated at \(p\) and \(u\) is upper unipotent. For each \(r\in\mathbb N\), `satakeRingHom` maps the rational level Hecke algebra to the complex group algebra of the cocharacters. Under `AddMonoidAlgebra.ofCoeff` it agrees with `satakeTransform`.

The proof uses the description of convolution by the action of representatives on cosets. If \(tu\) and \(sv\) have exponents \(a\) and \(b\), then
\[
(tu)(sv)=(ts)(s^{-1}us)v.
\]
The diagonal point \(ts\) has exponent \(a+b\). Conjugation by \(s\) rescales each matrix entry and preserves the upper unipotent radical. Thus the product representative has exponent \(a+b\). The normalizing weight \((\sqrt p)^{-r\langle 2\rho,a\rangle}\) is multiplicative in \(a\) by the additivity of `twoRhoPairing`. Expanding the finite convolution sum now gives multiplication in the cocharacter group algebra. The identity coset has exponent zero and weight one, so its characteristic function maps to the group algebra unit.

`satakeTransform_apply` expresses the coefficient at \(a\) as the sum of the rational Hecke coefficients over the fibre of \(a\), cast to \(\mathbb C\) and multiplied by \((\sqrt p)^{-r\langle 2\rho,a\rangle}\).

The normalization and the convolution property come from Cartier, *Representations of \(p\)-adic groups: a survey*, Corvallis Part I (1979), §4.2, printed pp. 146–148. Here the convolution calculation uses finite coset sums and the supplied Iwasawa exponents.
