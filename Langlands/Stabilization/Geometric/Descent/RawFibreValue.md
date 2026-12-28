# A function on rational classes from the central projection

Fix an ordinary label \(e\), a quotient \(q:G\to Q\) by the central
torus, levels \(K\), a raw invariant family \(f\) and coefficients
\(C\). Assume the central projection at \(e\) when \(e\) is elliptic.
`RawInvariant.fibreValue` is a function on the rational classes over
the semisimple part of \(e\) in \(Q\). For an elliptic label its value
at \(d\) is the mass of the rows over \(d\) in any finite realized
expansion. For other labels the function is zero. This regroups Arthur,
*A stable trace formula I. General expansions and coefficients*, §2,
pp. 27–30, (2.4)–(2.6), for use in *A stable trace formula II. Global
descent formulas*, §1, pp. 11–13, (1.4).

Independence of the realized expansion and finite support follow from
`InvariantExpansion.fibreMass_eq` and `support_fibreMass`. Every class
of nonzero value admits a bounded representative. For such a class the
weight at the image levels is one, independently of the representative
in \(Q\). Thus multiplication by the weight fixes the function. Under
`C.EllipticInputs`, `sum_fibreValue` recovers \(C.aEll(e)\) as the
weighted sum. For a nonelliptic label this uses the support condition
on \(C.aEll\).

At a bounded lift with complete invariant rows, hyperspecial levels
outside \(S\) and containment of the integral levels at almost all
places, `fibreValue_of_rows` computes this function as the descendant's
normalized orbit sum. This uses `fibreMass_eq_value` in the elliptic
case and vanishing from the row conditions otherwise.

`SystemSlice.fibreValue_eq` applies this calculation to a resolved
coefficient system with raw families. It assumes admissibility, ambient
projection for all elliptic labels over the given semisimple class,
`DescendantLevelsStatement`, `UnipotentRawProjectionStatement` and the
slice's `ComparisonInputs` (finite local unipotent classes, measure
ratios on representatives and ordinary descent). `measuredOfProjection`
and `sliceRows` supply the needed rows at this one lift.

Independently, `SystemSlice.endoscopicValue_eq` uses noncentrality,
`DescendantDimensionStatement` and the induction hypothesis of II,
p. 15. The descendant is strictly smaller and the raw source gives its
central quotient. The unipotent comparison there and coefficient
recursion (I, §7) identify the two coefficient functions on the orbit.
Both sums retain the rational component denominator. This comparison
concerns the inner sums and leaves the ambient endoscopic comparison open.
