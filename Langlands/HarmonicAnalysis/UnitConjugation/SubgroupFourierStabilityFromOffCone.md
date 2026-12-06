# Fourier stability of regular subgroup orbital vanishing

`subgroupFourierStabilityFromOffCone` proves
`SubgroupFourierStabilityFromOffConeStatement`. For a finite-dimensional
noncommutative semisimple algebra over a characteristic-zero nonarchimedean
local field and an open finite-index subgroup of units containing the
commutators, it shows that Fourier transform for an invariant pairing
preserves regular subgroup orbital vanishing. Its hypotheses are
local integrability of the Fourier transforms of the regular subgroup
orbital distributions, regular subgroup orbital density in strictly smaller
semisimple algebras, and the off-cone descent implication.

The Fourier transform of a subgroup orbital distribution is subgroup
invariant because pullback by conjugation commutes with Fourier transform
for the invariant pairing. The clopen cutoffs defined by the norm of the
trace polynomial from `FourierStabilityFromOffCone` preserve subgroup
orbital vanishing and vanish on the central nilpotent translates.
Smaller-dimension descent gives zero on each cutoff. The local density
allows the dominated-convergence argument of
`annihilates_of_locallyIntegrable_of_offCentralNilpotent`.

This uses the off-cone and Fourier steps of Harish-Chandra's proof of
orbital density, *Admissible invariant distributions on reductive p-adic
groups* (1999), Corollary 3.10 and Lemma 3.16, printed pp. 25–29.
