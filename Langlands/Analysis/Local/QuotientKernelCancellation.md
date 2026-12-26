# Cancelling a common kernel in Weil integration

Let \(p:C\to G\) be a continuous open group homomorphism and let
\(L=p^{-1}(H)\) for a subgroup \(H\le G\). These data form an
`OpenProjection`. In applications to connected enlargements an extra
central group can occur in both the ambient group and the stabilizer.
Its volume must cancel, even when the homomorphism on points has only
open image. The calculation here uses just the two group integrals.

## The quotient chart

The identity \(yx^{-1}\in L\iff p(y)p(x)^{-1}\in H\) gives an
injection `chart` from \(L\backslash C\) to \(H\backslash G\).
It is an open embedding by the open quotient property of the two
coset maps, as in `leftQuotientHomeomorphOfOpenHom` without the
assumption that every coset meets the image.

`SameKernel` specifies one measure on the kernel of \(p\). For every
nonnegative measurable \(f\) on \(C\), its kernel integral
\(F(p(c))=\int f(kc)\,dk\), extended by zero off the image, is
measurable and has the same integral against \(dg\) as \(f\) against
\(dc\). For a measurable function on \(C\) and a measurable function
on \(H\) related by this same kernel formula on \(L\) and zero
extension, their integrals on \(L\) and \(H\) agree. Neither clause
mentions a measure on the orbit space.

Suppose \(H\) is closed, \(G\) is a second countable locally compact
Hausdorff group, \(dg,dh\) are finite on compact sets and \(dh\) is
right invariant. Use Borel structures on the groups and quotients
as in `SameKernel.measure_chart`. For a compatible quotient measure
\(\nu\) on \(H\backslash G\), a normalizing function \(\rho\) for
\(dl\), and a measurable set \(S\) in \(L\backslash C\), the result is
\[
 \nu(\mathrm{chart}(S))=\int_C 1_S(Lc)\rho(c)\,dc.
\]
Indeed, take the kernel integral of the integrand on the right.
Its \(H\)-average at \(p(c)\) is the \(L\)-average at \(c\), by the
subgroup formula applied to the right translate by \(c\). This average
is \(1_S(Lc)\) by normalization. Outside the chart every translate
misses the image of \(p\), so the average vanishes. The nonnegative
Weil formula in `QuotientNormalizingFunction` finishes the proof.
In particular two such projections from the same measured pair give
the same mass to corresponding chart images.

## Normalization on a point

If \(H=G\), `IsCompatible.full_mass` computes the ambient measure of
any measurable set as its subgroup measure times the total mass of the
quotient. This follows by averaging the indicator, using right invariance
on the subgroup. When \(dg\) is positive on nonempty open sets,
`IsCompatible.full_mass_one_iff` shows that the quotient has mass one
exactly when the subgroup measure pushes forward to \(dg\). The converse
cancels the positive finite mass of a compact identity neighborhood.
This tests the relative scale even for a zero-dimensional orbit.
