# Geometric cases and the smaller groups

James Arthur, *A stable trace formula I. General expansions*, §7,
pp. 90–95, chooses auxiliary data and uses smaller quasi-split groups
to define the proper terms in (7.1)–(7.4). `CoefficientCase F` packages
one problem for this induction over the number field `F`. It consists
of the global K-group, central torus and character, finite set of places,
test space, distribution bases and geometric coefficients. A set of cases
can specify the range of the induction, including any required conditions
on the data, normalization and set of places.

For an index `e` of a proper datum, `A.auxiliary e B` uses the chosen
extension and its own central character, tests and bases, retaining the
set of places. The coefficient family `B` is on precisely those bases.
`A.Uses e B` identifies the lower elliptic set with the stable elliptic
set for `B` and identifies the lower coefficients with the restriction
of its residual coordinates to stable indices. For the elliptic input
the restriction is extended by zero at inadmissible indices. This
convention does not require the unreduced residual vector of `B` to
vanish on inadmissible indices.

`ClosedUnderAuxiliaries` asks that each proper input be realized by such
a case in the set. `A.smallerCases` selects all cases in the specified
set with smaller derived dimension or, for non-quasi-split `A.G`, a
quasi-split group of equal derived dimension. The prescribed inner form
in the latter step for proper inputs is recorded by `AuxiliaryTransfer`.
These definitions impose neither stability nor equality of invariant
and endoscopic coefficients.
