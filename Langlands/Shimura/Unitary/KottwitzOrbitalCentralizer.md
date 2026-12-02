# Centralizers and associated Haar measures for stable base change

Write \(F=\mathbb Q_p\) for the field of the hyperspecial chart and \(U/F\)
for the unramified extension in `TestDatum`. The ordinary group of the chart
has geometric points isomorphic to \(\mathbb G_m\times\prod_{\tau:E\to\overline F}
\mathrm{GL}_n\). Thus `IsSemisimple` tests simultaneous diagonalizability in
the geometric matrix charts. Geometric centralizers of semisimple elements
are connected, so `IsStablyConjugate` uses conjugacy in this geometric group.
`TestDatum.IsNormOf` compares the image of the ordered arithmetic norm of an
extension point with the base point in the same geometric group.

`CentralizerModel` gives the connected reductive \(F\)-group representing
the appropriate centralizer. On each commutative \(F\)-algebra \(R\),
`centralizerOn` uses the twisted centralizer in \(G(S\otimes_F R)\) of the
image of the given point. Here \(S=U\) and the twist acts by arithmetic
Frobenius on the first tensor factor in the twisted case. The ordinary
case uses \(S=F\) and the identity twist. The naturality condition ties
the model to these equations on every affine test.

`centralizerSign` is \((-1)^{\operatorname{rk}_F Q-\operatorname{rk}_F I}\) for a
centralizer \(I\) and its quasi-split inner form \(Q\).
`QuasiSplitCentralizer` includes the quotient by the center and its adjoint
action for specifying the inner form. The split rank of the center is the
same for inner forms, so the difference of full split ranks equals the
difference of derived split ranks in Kottwitz's formula. [Kottwitz, *Sign
changes in harmonic analysis on reductive groups*, printed pp. 289–290,
296–297](https://doi.org/10.1090/S0002-9947-1983-0697075-6)

`CentralizerTangentVolume.AssociatedHaar` specifies the common invariant
top-degree differential by its value at the identity. The reference basis is
over \(F\) in the centralizer of the chosen base point. An ordinary
centralizer is compared to it by geometric conjugation. For a twisted
centralizer, projection at the chosen embedding of \(U\) into \(\overline F\)
first identifies the geometric twisted centralizer with the centralizer of the
ordered norm. Indeed, over \(\overline F\), the equations in the cyclically
permuted factors determine all coordinates by the projected coordinate, and
the last equation says that this coordinate centralizes the norm. Conjugation
from the norm to the base point then gives the comparison. Changing the
conjugator acts by an inner automorphism of the connected reductive
centralizer and has determinant one on its Lie algebra. The determinant-one
condition makes the two bases evaluate equally under the transported
differential. [Clozel, *The fundamental lemma for stable base change*, §7,
printed pp. 297–298](https://doi.org/10.1215/S0012-7094-90-06112-5)

For the Haar scale, `IsCentralizerTangent` linearizes the similitude and
twisted centralizer equations at the identity. With \(X\) the first coordinate
and \(b\) the infinitesimal multiplier, \(Y=X-b/2\) is skew for the
involution. In `IsCayleyPoint`, the Cayley chart has unit
\((1+b/2)(1+Y/2)(1-Y/2)^{-1}\) and multiplier \((1+b/2)^2\).
The chart commutes with the twisted centralizer condition and has derivative
the identity at zero. In dimension \(d\), on sufficiently small boxes
\((p^m\mathcal O_F)^d\), the absolute Jacobian for the chosen differential is
constant. Their Haar masses are \(s\,p^{-md}\) for the common positive scale
\(s\). These equations use the base field's dimension and absolute value
for both measures and apply at \(p=2\) by using sufficiently small boxes.
They express the normalization by a common invariant differential in
terms of the actual Haar measures on the point centralizers. [Kottwitz,
*Sign changes in harmonic analysis on reductive groups*, printed
p. 290](https://doi.org/10.1090/S0002-9947-1983-0697075-6)
