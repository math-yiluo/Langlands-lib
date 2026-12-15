# Matching of normalized unit factors at tame places

`KPTraceCoverData.kpTraceTameUnitTransfer` restricts `KPUnitHeckeComparison`
to the finite tame completions, ranks, Hilbert symbols and coefficient
characters of a given global cover. In the range where the degree is
coprime to every composite integer up to the rank,
`tameUnitTransfer_of_coprime` proves this using `kpUnitHeckeComposite`.
`tameUnitTransfer_of_unrestricted` gives the implication from
`KPUnitHeckeUnrestrictedStatement` for arbitrary degree. Both use the
inverse arithmetic pairing and the equality of the normalized absolute
value of the degree to one at a tame place.

`tameUnitMatch` assumes this local transfer and compatible global central
characters. Suppose both central averages of the integral test functions
are normalized to one at the identity, with the local characters obtained
by restriction. Then these averages satisfy `kpTraceFiniteMatch`.

The proof uses `kpTraceLinearTailUnit_level` and scalar parametrization of
the linear centre to obtain the linear spherical coset function. For the
cover it uses `kpTraceTailUnit_level` and transports the result via
`traceLocalEquiv_level` to the normalized splitting in twisted coordinates.
The two character requirements follow from `finite_coefficient` and
`finite_power` for the compatible global pair. The identity then follows
by applying unit transfer to the local Steinberg character, whose values
on torus defects are given by `kpFinitePlaceKernelCharacter_defect`.
