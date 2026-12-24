# Testing the local theorems on transfer families

`MainTermsLaws` states equivalent tests for the four propositions of
`Statements`. It combines the defining formulas of Mœglin–Waldspurger,
vol. 1, II.1.10(8), II.1.12 and II.1.15 with the hypotheses on support
in II.1.16 and III.7.4(1).

For stability, test on the stable kernel. There the invariant integral
must equal the sum of the smaller stable evaluations multiplied by
the inverse ambient indices. The lower rows are evaluated on their
original stable geometric domain.

For each comparison, take an arbitrary tuple of stable geometric
distributions on the Levi endoscopic data. Its weighted sum must equal
the invariant row of its ordinary transfer. In the regular version the
support condition is imposed on that transfer after summation. The full
comparison implies this regular restriction. The version with \(B\)
tests every system separately. These equivalences use `LeviTransfers.image`
and `Descends`. They leave the proof of the test identities themselves
to the stability and comparison arguments.
