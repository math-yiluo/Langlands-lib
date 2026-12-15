# Grouping the ordinary discrete spectrum at a fixed outside system

`KPOrdinaryFibreStatement` starts with a family of ordinary rank-two pairs
outside a finite set, each realizing the Euler polynomials of an isobaric
datum almost everywhere. Fix a Hermitian reference family. Take all indices
matching its trace and determinant at every outside place and let `L` be the
set of isobaric data realized by those indices. Then `L` carries a common
linear spectrum and has at most one element. It is inhabited exactly when
there is a matching index.

For any discrete word expansion on the original family, replace the matching
indices by `L`, using the reference family and the sum of all matching
weights there. Keep the complementary terms unchanged. The resulting
expansion has the same sums for every word, with `L` as the designated
fibre in `KPDiscreteWordFibre`.

This is an internal consequence of the rank-two formula for the Euler
polynomial, `KPCommonLinearSpectrum.subsingleton` and additivity of
unconditional sums. It allows repeated occurrences of the same datum,
including residual contributions, in `KPDiscreteWordSum`.
