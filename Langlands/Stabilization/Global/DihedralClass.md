# The type (a) dihedral comparison for split SL₂

`DihedralClassStatement` compares the two sides of Arthur, *The endoscopic
classification of representations*, p. 143, (3.3.9)–(3.3.10), with the
type (a) formula of Labesse and Langlands, *L-indistinguishability for
SL(2)*, Proposition 6.7, pp. 774–775. It is a consistency check at a
single class on a matching family of tests.

## The class and its two preimages

Use `HeckeSystem.ClassIdentity` with the identity quotient and subtract
the stable split summand from the discrete form. Write \(x,y\) for their
respective values at the class \(c\). `Dihedral.Pair` specifies the split
group, a quadratic norm-one torus, the coordinates of its ordinary datum
and a unitary adelic character trivial on rational points and distinct
from its inverse. The two distinct classes represented almost everywhere
by these characters both transfer to \(c\). `Pair.Only` imposes the
type (a) support condition at the test. Only these two classes on this
datum can contribute over \(c\), and either value can vanish. Compare
Labesse–Langlands pp. 766 and 773–774 for the single torus and the
character count with determinant subgroup \(A=\{1\}\).

Write \(a,b\) for the two torus evaluations. The coefficient from
`SL2CoefficientStatement` is \(1/4\), so \(x-y=(a+b)/4\).

## Packet evaluation

For the same product test `PacketTest` gives finite lists of irreducible
local actions with signs whose squares are one. Write \(U\) and \(D\)
for the products of unsigned and signed local trace sums. This is the
finite calculation with the spherical contribution outside the indicated
places normalized to one. See Labesse–Langlands pp. 762 and 766 for
the local sums and the global sign. In the index formula on p. 773,
\(A=\{1\}\) gives \(d=1\). Proposition 6.7 then assigns stable weight
\(1/2\) and discrete multiplicity one exactly for positive global sign.
The sum \(M\) weighted by this indicator equals \((U+D)/2\).

The comparison keeps both sources of error visible,
\[
 x-M=(y-U/2)+\frac{(a-D)+(b-D)}4 .
\]
Thus under the summed transfer evaluation \(a+b=2D\), the discrete
multiplicity formula is equivalent to the stable evaluation \(y=U/2\).
This algebraic assertion applies to any supplied local lists. Identifying
them with a given packet, verifying the class support, and establishing
the character evaluations are separate inputs to its application.
