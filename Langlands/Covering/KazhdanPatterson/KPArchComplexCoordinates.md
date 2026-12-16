# Complex coordinates for a trace place

At a complex place `linearModel` identifies the local linear group with
$\mathrm{GL}_r(\mathbb C)$ by the isometric field identification. Under
this map the trace Weyl factor is the complex modulus of the Weyl
discriminant, since the multiplicity of a complex place is two.

As in the rank-two construction in `KPArchComplexStar`, the complex
place pairing is trivial. Here `splitEquiv` uses the product splitting
`WeilHilbertSymbol.kpComplexPlaceCoverEquiv` in arbitrary rank. In this
splitting write $P$ for the linear projection expressed in the complex
model and $\chi$ for the inverse coefficient character on the first
factor. Then `coverTest` sends $f$ to

$$g\longmapsto \chi(g)f(P(g)).$$

This function is anti-genuine. The supplied cover topology makes $P$ a
local homeomorphism. It is proper by surjectivity and finiteness of its
kernel, so compact support pulls back. To prove continuity of the test,
first prove continuity of the splitting using openness of the power map
at one. Dividing a cover element by the lift of its projection gives a
continuous map to the finite discrete kernel, through which $\chi$ factors.
Thus $\chi$ is locally constant.

For the star with trivial sign the determinant correction is one. The
star is an $n$-th power and $\chi$ is trivial on such powers and their
conjugates. Evaluating at a representative of each coset therefore gives
`coverIntegral_eq`, expressing the cover orbital integral of `coverTest`
as the linear orbital integral with the argument raised to the $n$-th
power in the complex model. The centralizer quotient and its measure stay
fixed throughout.
