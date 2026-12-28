# Normalized rational orbits at a fixed set of places

The rational descent formulas in Arthur, *A stable trace formula II.
Global descent formulas*, §1, (1.4), pp. 11–13, and §2, (2.8), use a
sum of unipotent coefficients for each rational semisimple class.
`RationalOrbitData` gives sufficient conditions for identifying these
inner terms one class at a time, for a general central quotient \(q\).
It uses a resolved coefficient system with raw families as in Arthur,
*A stable trace formula I. General expansions and coefficients*, §§2, 7.

Fix an admissible ordinary label \(e\). The inputs are as follows.

* For elliptic nonunipotent labels with the same semisimple part as \(e\),
  require the central projection at the levels of the raw family.
* For every rational class over this semisimple part admitting a bounded
  representative, require one such lift with a system slice and its
  `ComparisonInputs`. These comprise finiteness of local unipotent
  classes, representative measure ratios and ordinary descent.

No lower bound on the set of places is added to these conditions. The
unipotent part of the projection follows from the raw source, since
admissibility depends only on the semisimple part. `values` uses the
ambient `RawInvariant.fibreValue`. It has finite support, vanishes off
the classes admitting bounded lifts and recovers the invariant
coefficient under summation for any choice of outer representatives.
If another function agrees with it where the outer weight is nonzero,
`weighted_eq` identifies that function times the weight with `values`
everywhere.

Under `DescendantLevelsStatement` and `UnipotentRawProjectionStatement`,
`eq_value` computes `values` at **every** compatible choice as the
normalized invariant orbit sum. For a noncentral semisimple part,
`eq_endoscopicValue` gives the same result with endoscopic coefficients
under `DescendantDimensionStatement` and the induction hypothesis of II,
p. 15, on the system. Both normalized sums use the order of the quotient
of rational points of the full and connected centralizers in the
quotient group.

Consequently, at each class with a bounded lift one may choose either
kind of sum on any one compatible slice. `unique` proves that these
choices, together with zero on the other classes, specify a unique
function. This identifies the terms in (2.8) without yet identifying
their weighted sum with the ambient endoscopic coefficient.
