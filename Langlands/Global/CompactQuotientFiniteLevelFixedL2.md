# Descent of level-fixed \(L^2\) classes

Let \(X=\Gamma\backslash(G\times A)\), let \(S\) be the slice over \(bK\)
for an open subgroup \(K\subseteq A\), and let \(Y=\Delta\backslash G\)
be the corresponding real quotient. The module
`CompactQuotientFiniteLevelL2` equips the slice and real quotient with
measures induced by a measure \(\mu\) on \(X\). Throughout, the quotient
measurable spaces are Borel.

`finiteLevelL2Restrict` restricts ambient complex \(L^2\) classes to \(S\).
It is a contraction because the norm after restriction is computed using
\(\mu|_S\). It commutes with measure-preserving translations by \(G\times K\).
If a class vanishes almost everywhere for \(\mu|_{X\setminus S}\), extending
its restriction by zero recovers the original class.

For the descent results, \(X\) is compact Hausdorff, \(\mu\) is finite and
regular, and \(K\) is compact with Borel measurable multiplication and a
left-invariant probability measure. Suppose every right translation by \(K\)
preserves the slice measure. `mem_range_finiteLevelSlicePullback_of_fixed`
shows that every \(K\)-fixed class on \(S\) is a pullback along the projection
to \(Y\).

To prove this, approximate the class by a continuous function on \(S\) and
average its translates as a continuous-function-valued Bochner integral.
Left invariance makes the average constant on right \(K\)-orbits. It
therefore descends through the open quotient map to \(Y\), whose fibers
are exactly those orbits, as proved in `CompactQuotientFiniteLevelOrbits`.
The map from continuous functions to \(L^2\) commutes with the integral.
Every translate of the approximation has the same \(L^2\) error because
translation acts isometrically and fixes the class. The averaged error
is bounded by that same norm. Pullback is isometric, so its range is
closed by completeness of \(L^2(Y)\).

`mem_range_finiteLevelL2Pullback_of_fixed` applies this result to an ambient
class fixed by measure-preserving right translations by \(K\) and vanishing
almost everywhere off \(S\). Restriction descends to \(Y\), and extension
by zero gives the original class.
