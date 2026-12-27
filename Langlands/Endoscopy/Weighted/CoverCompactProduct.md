# The covering product on a compact subgroup

For a homomorphism \(p\), `kernelIndexRatio` is the order of its
kernel divided by the index of its image, in the nonnegative reals.
It is positive for finite kernel and finite index. This gives an
intrinsic description of the measure factor for the central product of
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4,
pp. 144–146, when the comparison subgroup is compact.

Use the notation \(f(a,b)=z(a)j(b)\) of `CoverProductMass`. Let
\(W,J,K\) be the integral levels of a `CoverReduction`, with
\(J=j^{-1}K\). For \(U\) containing \(z(W)\), `compactProduct` is
the homomorphism
\[
       p_U: W\times j^{-1}U\longrightarrow U
\]
given by \(f\). Its image index is `productIndex`. Its kernel has
the same order as the integral kernel on \(W\times J\). Indeed on
the kernel, \(j(b)=z(a)^{-1}\), so that for \(a\in W\) the conditions
\(j(b)\in U\) and \(j(b)\in K\) are both automatic.

For compact \(U\), `compactProduct_index_ne_zero` proves finiteness of
the image index. A point of \(U\) in the first congruence subgroup has
a lift \((a,b)\) in the product of the two first congruence subgroups.
Then \(a\in W\) and \(j(b)\in U\). Hence the image contains an open
subgroup of \(U\), of finite index by compactness.

With a reductive upper model and \(\ker q=j(H)\),
`compactProduct_mass` combines these facts with the integral count and
`CoverReduction.projected_mass` to prove
\[
  \operatorname{projectedMass}(qK,qU)
      =\frac{|\ker p_U|}{[U:\operatorname{im}p_U]} .
\]
The theorem includes finiteness of the kernel and nonvanishing of the
index. It makes no assertion that the two integers are equal.
