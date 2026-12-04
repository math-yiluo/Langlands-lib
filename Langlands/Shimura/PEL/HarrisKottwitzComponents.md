# Connected components of the Harris real adjoint quotient

`harrisKottwitzComponents` proves `HarrisKottwitzComponentsStatement` for the
quotient of the actual real point group by its full centre. The connected
components are finite and their number is positive.

At multiplier one, the real matrix coordinates are unitary for the
placewise signature forms. The curves from `exists_signatureUnitary_curve`
combine in the product of matrix units and pull back to the real algebra
coordinates. The common multiplier stays one, giving a continuous curve in
the actual real point group. For two points \(g\) and \(h\) with the same
multiplier, the point \(h^{-1}g\) has multiplier one. Translation of its curve
by \(h\), followed by the quotient projection, joins the adjoint images of
\(h\) and \(g\).

The positive scalar removed by `normalized` is central. Thus each adjoint
point comes from the section with multiplier of absolute value one. The
multiplier there is either \(1\) or \(-1\), and each of the two fibres maps
into one connected component. A map from the two-element type onto the
component set uses the identity and a representative of the negative
multiplier fibre when that fibre is nonempty. The quotient has an identity
point, so the component count is positive.

The component count is the factor that appears in Lemma 3.2 of R. Kottwitz,
*On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), printed p. 659 (PDF p. 7).
[Original article](https://doi.org/10.1007/BF02100620)
