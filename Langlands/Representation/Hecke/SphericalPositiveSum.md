# Summing the positive roots

For a finite reduced crystallographic real root pairing with base $b$,
`exists_simple_list` gives a list of indices in the support of $b$ whose
root sum pairs to two with every simple coroot. Applied to the dual pairing,
this gives a regular dominant translation written as a sum of simple coroots.

The construction uses the classical identity for twice the half-sum of the
positive roots. Mathlib's `RootPairing.Base.IsPos.induction_on_add` expands
each positive root as a list of simple roots. Concatenating the lists gives
the desired sum. The simple reflection at $i$ permutes the positive roots
other than $i$ by `RootPairing.Base.IsPos.reflectionPerm` and involutivity.
Their sum is fixed, so the reflection formula and nonvanishing of the simple
root imply that this part of the sum pairs to zero with the simple coroot.
The omitted root contributes two.
