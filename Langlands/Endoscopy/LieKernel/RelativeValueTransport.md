# Transport of the ordinary relative Lie algebra factor

`LieTrace.OrdinaryContext.RelativeValue.transport` takes a witness of a relative
value for two diagrams and constructs a witness with the same value for any
other two diagrams of the respective Lie pairs. It assumes that the quasi-split
group is connected reductive and that the ordinary context carries roots and
coroots compatibly. The latter assumption gives the commutative comparison
squares of `RelativeDiagramSquare`. The argument below is a direct calculation
from `OrdinaryGeometry` and the change of splitting term in `RelativeLiftTransport`.

## The quotient and its character

Write \(p,p'\) for the two comparison isomorphisms of cover tori, each
directed from an old diagram to a new one. Keep the quotient \(U\) and its
fixed dual point \(\kappa\). For the old quotient maps \(l,m\), the definition
`Diagram.CompatibleComparison.leg` gives the new maps
\(L=l\circ p^{-1}\) and \(M=m\circ (p')^{-1}\). On geometric points the two
isomorphisms act by conjugation and therefore fix the center in the cover.
The maps \(L,M\) remain jointly surjective and have the prescribed
antidiagonal central kernel.

For `IsSUElement`, compose the conjugating isomorphisms with the comparisons
on each side of the endoscopic square. If \(\varphi\) is the old map of
cover cocharacter lattices, use \(p'_*\varphi p_*^{-1}\) as the new map.
Compatibility with the maps from the cover tori gives the coroot condition
and the two restriction formulas. In the condition on the saturated lattice,
substitution of \(p_*^{-1}\nu\) gives precisely the old difference, with the
same nonzero integer multiplier. Hence \(\kappa\) still kills that lattice.

## Cancellation

For a ratio of lifts \(g\), let \(r_\sigma=g(\sigma g)^{-1}\) in the new
cover torus, and similarly use \(r'\) for the second diagram. If \(t_\sigma\)
is the first torus point of the old relative cocycle, the new one is
\(p(t_\sigma)r_\sigma\). Its image in the cover is the required expression
for the new lift by multiplication and cancellation. Applying the same
calculation to the second torus and using the inverse on the first leg gives
the new quotient cocycle
\[
 w=z\,L(r)^{-1}M(r').
\]
The local constancy of the factors gives local constancy of this product.

Let \(\delta,\delta'\) be the two lift pairings from the transported
splitting terms. The restrictions of \(\kappa\) along \(L,M\) are precisely
the dual points used for these pairings. Naturality and multiplicativity
of the torus pairing give the value \(III\,\delta^{-1}\delta'\) on the class
of \(w\). Since the two splitting terms become \(I\delta\) and
\(I'\delta'\), the relative value is unchanged by
\[
 \frac{I\delta}{I'\delta'}\,III\,\delta^{-1}\delta'
   = \frac{I}{I'}\,III .
\]
