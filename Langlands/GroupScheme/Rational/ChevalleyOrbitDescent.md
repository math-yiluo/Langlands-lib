# Height descent for Galois-invariant orbit lifts

This module provides the reduction of positive absolute roots used to prove
Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §2.9(c), Lemma 2.9.14.
It uses the trace of a root, the sum of its translates over all Galois automorphisms
of the splitting field. Trace and height are computed in the integral root span.

The trace of a positive root is nonzero and is a nonnegative integral combination
of simple roots. It pairs positively with some simple coroot, by positivity of the
root form. Reindexing the trace shows that it pairs equally with every coroot in
that simple coroot's orbit. A singleton block contributes a simple coroot and
an adjacent block contributes the sum of its two simple coroots, so every block
in the orbit contributes a positive term to the height decrease under the orbit
lift. The lift commutes with the Galois action, and the trace has height equal to
the root's height times the order of the Galois group. Hence the orbit lift
strictly lowers the height of the root.

Strong induction on positive height gives
`GaloisCompatiblePinningData.exists_fixed_titsNormalizer_simpleBlockRoot`.
If the next height is positive, compose the corresponding lift with the element
from the induction hypothesis. If the next height is negative, the sign-change
criterion for the orbit lift already identifies the current root as simple or
the positive sum in an adjacent block. All lifts in the resulting product are
fixed by Galois as normalizer points.
