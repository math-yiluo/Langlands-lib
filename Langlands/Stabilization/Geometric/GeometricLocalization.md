# Localization of the geometric expansions

James Arthur, *A stable trace formula I. General expansions*, §1,
pp. 15–17, uses admissible supports and distributions lying over
semisimple classes. In §7, pp. 95–97, Lemma 7.2, variation of the test
functions recovers the coefficients. These definitions separate the
local input for that argument from the global sums.

`ζ.locus V p` contains the points of all classes with semisimple class in
the geometric part `p`. `ζ.WeylConstant V` expresses invariance of the tuple
of adjoint characteristic polynomials between a semisimple representative
and any point over the same part. In the orbital range all tests and parts
are allowed. In the elliptic range `tests` is the submodule with admissible
support and `allowed` requires admissibility of the locus.

`T.Bounded X` means that finitely many test supports cover `X`. This
formulation takes account of the central equivariance of the tests.
`T.LocallyFinite P` requires that only finitely many parts from `P` meet
each such `X`. The condition refers to the loci before one evaluates
any distributions. `D.blockSum d f` sums the evaluations of the family
`d` on `f` using `finsum`. Its use in expansions requires a finiteness
proof since `finsum` returns zero for infinite support.

`D.LocalVariation k` is an explicit local geometric hypothesis for the
converse implications. For any allowed part and test, one can prescribe
the same values there and zero elsewhere on any finite list of invariant
basis distributions. The interpolating tests must belong to the prescribed
test space and range, have a common support bound independent of the list,
and preserve stable nullity when the original test is stably null. The
original test can be arbitrary even in the elliptic range. This records
the local interpolation needed to pass from admissible tests to a
distribution on the full test space at an admissible part. No existence of
an interpolating test is asserted here. In particular the definition makes
no assumption that multiplication by an arbitrary smooth invariant cutoff
preserves the Hecke space.
