# Normalization of a flat affine model with smooth generic fibre

Let \(R\) be a discrete valuation ring, \(K\) its fraction field and \(A\)
a flat finite-type \(R\)-algebra with smooth generic fibre. Put
\(\widehat R=\varprojlim R/\mathfrak m^n\), \(\widehat K=\operatorname{Frac}(\widehat R)\)
and \(B=\widehat R\otimes_R A\). Let \(N\) be the integral closure of \(A\) in
\(G=A\otimes_R K\), and \(N'\) the integral closure of \(B\) in
\(H=B\otimes_{\widehat R}\widehat K\).

`integralClosureDvrCompletionEquiv` is the canonical \(B\)-algebra isomorphism
\[
B\otimes_A N \;\simeq\; N'.
\]
On a pure tensor \(b\otimes z\) it sends \(b\otimes z\) to \(b\,g(z)\), where
\(g\colon G\to H\) is the map on generic fibres. This formula is
`integralClosureDvrCompletionEquiv_tmul`. The accompanying theorem
`finite_and_baseChange_integralClosure_genericFibre_dvr` proves that \(N\)
is a finite \(A\)-module.

The fraction field of a DVR is its localization at a uniformizer \(\pi\).
The image of \(\pi\) is still a uniformizer in \(\widehat R\). Thus \(G\)
and \(H\) are the corresponding principal localizations of \(A\) and \(B\).
The universal property of \(G\) makes `genericFibreMapToDvrCompletion`
the unique \(A\)-algebra map \(G\to H\).

Smoothness persists under the fraction-field extension \(K\to\widehat K\),
so \(H\) is reduced. The complete Noetherian local ring \(\widehat R\) is
Nagata, as is its finite-type algebra \(B\). The Nagata finiteness theorem
for integral closure in a reduced algebra essentially of finite type gives
finiteness of \(N'\) over \(B\). The map \(A\to B\) is faithfully flat,
and \(\pi\) acts injectively on \(A\) by flatness over \(R\).

For each \(n\), evaluating an element of \(\widehat R\) at \(n\) gives a
class in \(R/(\pi^n)\). Subtracting a representative puts the difference in
\(\pi^n\widehat R\), by the kernel formula for this evaluation. Applying this
to coefficients of pure tensors and adding proves that \(A\to B/\pi^n B\)
is surjective. The finiteness descent and approximation theorems in
`PrincipalLocalizationNormalization` now give finiteness of \(N\) and
bijectivity of the displayed map.

This construction gives the affine smooth-generic-fibre comparison used in
the Stacks Project, version `ed88ff78`, *Semistable Reduction*, Lemma 8.2,
pp. 33–34. For flat algebras with normal generic fibre, comparison with the
integral closure in the total ring of fractions is
`integralClosureGenericFibreEquivTotalFractions`. The denominator argument
here gives the two affine finiteness and base-change conclusions of
*Resolution of Surfaces*, Lemma 11.6, pp. 31–32, in the DVR case.
[Stacks 0C2T](https://stacks.math.columbia.edu/tag/0C2T), [Stacks 0BG9](https://stacks.math.columbia.edu/tag/0BG9).
