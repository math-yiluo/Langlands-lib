# Conjugation by the point of the scaling character

`sl2Dilation` proves `Sl2DilationStatement`. For a tangent vector \(x\),
write \(X\) for its corresponding derivation at the counit under
`kernelCounitDerivationLieEquiv`. Let \(i\) be the inclusion of constants
in the dual numbers and let \(\varepsilon=(0,1)\).

The identity-map case of `hopfConv_affineMap_lieKernel` gives the
convolution coordinates of the dual-number point representing \(x\)
as \(1+\varepsilon(i\circ X)\). The coordinates of the constant lift
of an affine point with character \(\chi\) are \(i\circ\chi\). Hence
\(\chi*X=Y*\chi\) implies
\[
 (i\circ\chi)(1+\varepsilon(i\circ X))
   =(1+\varepsilon(i\circ Y))(i\circ\chi)
\]
in the convolution algebra, since postcomposition by \(i\) preserves
products. Multiplication of points gives convolution and the coordinate
map is injective. Cancel the constant lift on the right to obtain
\(\operatorname{Ad}(g)x=y\).

Transport the triple through the Lie equivalence and apply
`sl2Character`. Its character determines an affine point by `pointEquiv`
and a rational section by `AffineWeil.sectionsCoeffEquiv`. For each
weight \(m\), take \(y=t^m x\). Linearity of the Lie equivalence and
the convolution identity give precisely the hypothesis of the preceding
conjugation argument.
