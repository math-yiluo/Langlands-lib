# The twisted Frobenius homomorphism on geometric points

The split chart and the geometric grading in `FacetGeometricGrading` give
pointwise formulas for geometric automorphisms and the Frobenius twist.
This module bundles those formulas as group homomorphisms for comparison
with the action on reductions of integral sections.

For the split chart $S$ over $k$, `SplitChart.autPointsHom` first identifies
$S.G(\bar k)$ with the points of the base change via the inverse of
`Lie.affineBaseChangeEquiv`. It postcomposes each point with the given
automorphism using `affinePointsTarget` and transports the result back.
Each step preserves multiplication. `SplitChart.autPointsHom_apply` identifies
the composite with `S.autPoints` by unfolding the maps.

For a geometric grading $\Gamma$ over a finite field, write $c$ for
`Γ.conj` and $\vartheta$ for the pinned lift of `Γ.twist`. Then
`GeometricGrading.twistedFrobeniusHom` sends $g$ to
\[
  \vartheta\bigl(c\,\operatorname{Frob}_k(g)\,c^{-1}\bigr).
\]
The three factors are the map on coefficient points induced by arithmetic
Frobenius, conjugation by $c$, and the preceding homomorphism for
$\vartheta$. `GeometricGrading.twistedFrobeniusHom_apply` gives the
definitional equality with `Γ.twistPoints (arithmeticFrobenius k • g)`.
