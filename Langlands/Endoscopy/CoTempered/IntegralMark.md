# Reordering at the marked character

The comparison in AGIKMS, Theorem 6.5.1, Step 5, uses the same integral
and scalar in two realizations of a change of order. This module derives
the two integral tests of `MatchedReorder.Tests` for the arrows constructed
in `IntegralSeries`.

`StandardIntegral.natural` works with two possibly different inducing spaces.
Suppose the parabolics and lift agree, the source Levi is closed and the
measures transported to the lift quotient coincide. A Levi equivalence
induces a map on source sections and a map using the translated equivalence
on target sections. To prove that they commute with the two Weyl integrals,
apply the Levi equivalence to the weak integral on the first space. The
resulting integrand is the one for the transformed section, so uniqueness
of smooth weak integrals gives the identity at each group element.

For a continued family, `Series.IntegralData.Mark` specifies membership of
the marked character in the initial region, equal source and target
parabolics, equal representatives, an equivalence on the source Levi,
equality of the transported quotient measures and agreement of scalars.
The measure comparison uses heterogeneous equality because the quotient
types depend on the parabolics and lift. After identifying these, the two
measurable structures agree because they are Borel. The target coordinates
undo the inducing identification in the family and then apply the Weyl
translate of the source equivalence. `Mark.arrow_eq` uses this cancellation,
the initial formula in `IntegralData.integral` and naturality to identify
the entire reordering map with the prescribed scaled integral.

`Mixed.IntegralDiagram.tests` applies this argument on both sides of the
marked diagram. Evaluation at the identity and `StandardIntegral.value_iff`
give the smooth-dual scalar formulas with the common measure. The two
identities for the extension on the inducing values remain hypotheses.
