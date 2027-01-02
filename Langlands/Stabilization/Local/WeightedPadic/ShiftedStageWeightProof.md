# Specialization at the inner inducing parameter

`shiftedStageWeight` proves `ShiftedStageWeightStatement`. Fix the inner
parameter $\nu$ and the specified model $\pi$. Write $t=\nu+\mathrm{pull}(s)$
for the translate parametrized by the outer torus. We compare the outer
weighted character with the given continuous function $g$ along this
translate, including the phase of the inner twisted origin.

## A common description of the traces

Take an outer weight block and one composite block at the given level. For
the latter use `FaceGallery.exists_level`, which factors the integrated
test at every parameter. Its compressed test operator is a finite sum of
phases times fixed matrices by polynomial integration and linear compression.
The lemma `same_level` identifies the raw chamber traces of any two regular
compressions at this level as germs. Indeed the two inclusions into the full
fixed space give mutually inverse maps in block coordinates. The chamber
comparison for nested levels intertwines the chamber operators, and the
factorizations of the same integrated test intertwine the test operators.

For each outer chamber, `one_chamber` uses `shiftedStageIntertwining` with
`projectedDenominator` to choose a containing composite chamber and two
fractions. Take the intersection $\Omega$ of all their regular sets. It is
open. For each chamber, both denominators are nonzero on a dense open set of
outer parameters. When the outer block is regular there, intertwining implies
invertibility of both fractions. Thus $t$ lies in $\Omega$ on a dense open
set of outer parameters, by finiteness of the chamber set.

Use these fractions at the extended displacement to form the chamber
operator and pair it with the polynomial test. By `ShiftedLaurent.fraction`
these scalar chamber functions have Laurent presentations on $\Omega$.
At a regular composite point in $\Omega$, openness and agreement of the
fractions identify their germs with the original ones. The family germ law
allows the chosen containing chamber in the induced family. By `same_level`
the dense description of $g$ therefore applies on its intersection with the
regular set of the fixed composite block and $\Omega$. The former set is
open and dense, so `ShiftedLaurent.specialize` identifies every existing
weight of these chamber functions on $\Omega$ with $g$.

## Restriction to the translate

For the dense open set of outer parameters above, the two intertwining
comparisons hold near zero displacement. `ShiftedLaurent.compare` removes
the two Haar scales from the chamber operator. The shifted test comparison
`shiftedStageCompression` leaves the factor
$z(s)=\mathrm{phase}(e(H_M(j_Q(1))),s)$ in the trace. The outer compression
has weight $J(\pi,s,f)$ by the weighted character formula, so the scalar
chamber functions at $t$ have weight $z(s)^{-1}J(\pi,s,f)$. This gives
$J(\pi,s,f)=z(s)g(t)$ on the dense open set. Both sides are continuous
in $s$ for this fixed $\pi$. At zero the phase is one and $t=\nu$, giving
the desired equality without a regularity condition at either center.
