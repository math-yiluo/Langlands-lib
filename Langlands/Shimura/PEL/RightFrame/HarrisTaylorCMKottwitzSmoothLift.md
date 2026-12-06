# Smooth adelic lifts of the test on the Harris quotient

The positive split centre and the group \(G_1 \times G(\mathbb A_f)\) used in
Kottwitz's quotient trace formula give a direct product description of the full
adelic group. Here \(G_1\) consists of the real points whose multiplier has
absolute value one. The equivalence `kottwitzSplitCoordinates` uses the square
root of the absolute real multiplier for the positive coordinate. Its second
coordinate is `kottwitzQuotientProjection`.

The function `kottwitzAdelicLift` attaches a radial cutoff \(b\) to the product
of a real test \(f\) restricted to \(G_1\) and a finite adelic function \(v\).
In split coordinates its value is
\[
  b(r)\,f(g_1)\,v(g_f).
\]
The theorem `isAdelicTestFunction_kottwitzAdelicLift` assumes that the group
scheme is smooth of relative dimension \(d\), the radial cutoff is smooth on
\(\mathbb R\) with compact support on the positive coordinates, and \(v\) is
continuous and compactly supported with left and right open level invariance.
Under these hypotheses the lift lies in the adelic test space.

The absolute value and square root of the real multiplier are smooth on the
ranges used in the lift. Dividing the real point by the radial coordinate is
smooth in the ambient tensor algebra coordinates. The local smooth extensions
from the real test then give smoothness on the archimedean slices. The
relative smoothness witness supplies the archimedean manifold and identifies
this smoothness with the plot condition in the adelic test space. Compact
support follows from the product support in split coordinates, and the two
finite levels pull back along the finite adelic equivalence.

This construction derives an adelic test from the group decomposition used in
Robert E. Kottwitz, *On the \(\lambda\)-adic representations associated to
some simple Shimura varieties*, Inventiones Mathematicae **108** (1992),
§4, printed pp. 659–660.
