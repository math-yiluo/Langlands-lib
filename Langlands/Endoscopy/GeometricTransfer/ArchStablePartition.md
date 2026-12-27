# Stable and auxiliary sums over archimedean parameter fibers

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.5.2 and I.5.7 use geometric distributions on an auxiliary
extension and stable distributions on the stable quotient, with support
prescribed downstairs. This module derives the decomposition for a finite
set of semisimple parameters, including the empty set.

`ArchIntegrals.TargetFibers` assumes a continuous parameter on the base,
smooth after pullback, and the invariance conditions for individual and
stable regular orbital integrals. It requires rational Jordan decompositions
with parameter unchanged on deleting the unipotent part. On semisimple
points membership in the prescribed set $U$ must be equivalent to having
parameter in $s$. The `piece` at $i \in s$ consists of semisimple points
with that parameter. Identifying single pieces with single stable classes
requires classification by the parameter, separately from these hypotheses.

`stablePartition` and `individualPartition` use the Fréchet stages of
`ArchContinuousTransfer`. The manifold model is finite dimensional by
local compactness. The quotient finality criterion of `ArchStages`
applies to each quotient as its own target. For an individual orbital
integral the cutoff criterion follows from the projection formula for
conjugation and the invariance of the parameter. For a stable sum the
parameter also agrees across the summands, as in `stable_cutoffs`.
`JordanParameter.preimage` identifies the inverse images with the required
support loci. Thus `TestStages.fiberPartition` applies in both cases.

`stableSum` and `auxiliarySum` give linear equivalences from the tuples of
distributions on the individual pieces to the distributions on the full
support. Both act by summation. The latter uses `geomEquiv` to retain the
finite rational orbit condition downstairs.

`sum_comp_iff` compares a stable tuple precomposed with stabilization to
an auxiliary tuple. Equality of the sums implies equality on each piece
by uniqueness in the decomposition of **supported** auxiliary forms.
The converse follows by summing. Thus `stable_sum_iff` tests annihilation
of the stable kernel one piece at a time, by factoring the sum through
the stable quotient and splitting that factor. With orbit representatives
as in `ArchSupport`, `forgetStable_sum` expresses compatibility with the
inclusion into geometric auxiliary distributions.
