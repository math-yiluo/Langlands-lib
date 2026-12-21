# Realizing an unramified scalar comparison

Fix a regular parameter $b$ of a normalized local Lie family $U$ over
$F$. Let $K/F$ be a finite unramified stage inside a separable closure
of $F$. Use the compatible algebra structure on a separable closure of
$K$. The unramified quotient has target $\Gamma$. Suppose the order of
the absolute Weyl group is a unit in the separable closure of $F$ and

$$
 [K:F]\equiv 1\pmod{|\Gamma|},\qquad
 [K:F]\equiv 1\pmod{U.\mathrm{scalarPeriod}(b)}.
$$

`LocalLieFamily.scalarRealization_nonempty` constructs a
`LocalLieFamily.ScalarRealization` over the canonical extended parameter.
It consists of a normalized upper family and a `ScalarComparison`, with
its map on separable closures specified and with a rational conjugacy
between the extended pinned representative and the upper one. The
comparison includes a bijection of rational classes, compatible up to
rational Levi conjugation with the chosen representatives of all classes.

This construction combines the pinning and ordinary class comparisons.
The chosen equivalence of separable closures gives an algebraic extension
and respects the sign of the additive valuation. The quotient comparison
and `LocalLevi.scalarExtension_integral` give an integral extended
pinning. Apply `LocalLieFamily.exists_scalar_normalized` to preserve the
pinned scales. For a regular toral lift of $b$, its image under the
closure equivalence represents the upper parameter. Thus the same toral
lifts allow both `TorusAlignment.scalar_classes` and
`LocalLieFamily.scalar_pinned_conjugate` to be applied. The comparison
of integral models is the identity on the base change of the lower model.
