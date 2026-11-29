# Power series over the residue field of a complete DVR

`exists_powerSeriesEquiv_of_completeDVR` presents a complete discrete
valuation ring `A` of positive characteristic and finite residue field as
`PowerSeries (IsLocalRing.ResidueField A)`. The ring equivalence sends `X`
to a prescribed irreducible element of `A`. It sends each constant series
to a lift of its coefficient.

This is the finite residue field case of Serre, *Local Fields*, II §4,
Theorem 2 (p. 33). The Lean proof obtains the coefficient field by
formal smoothness. The finite residue field is separable over the prime
field, hence formally étale. Its identity map lifts across the
maximal-ideal-adic completion of `A`, giving a ring section of reduction.

The adically complete power-series universal property in
`WeilConjectures.RingTheory.PowerSeriesUniversalPropertyComplete` then
extends the section and the choice of uniformizer to a ring map. Its
reduction is surjective because the constant series lift all residue
classes. It carries the maximal ideal onto the maximal ideal of `A`,
so successive approximation gives surjectivity. A nonzero power series
is a unit times a power of `X`, whose image is nonzero. This proves
injectivity.
