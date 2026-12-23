# Counting measure on the rational component quotient

`PrincipalCuts.Counting.ofHaar` constructs the pair of orbit measures used in
`SimultaneousTransfer.Components`. Let \(H\le Z\) be closed subgroups of a
locally compact second countable Hausdorff group \(G\), with \(Z\) abelian and
\(H\backslash Z\) finite. Fix a two-sided Haar measure on \(G\) and any Haar
measure on \(H\).

The normalization follows from the Weil formula. Transport the measure on
\(H\) to its copy inside \(Z\). Start with a Haar measure on \(Z\) and take
the compatible quotient measure given by `compatibleMeasureExists`. Right
translation carries the identity coset to every other coset, so the singleton
masses are equal. The common mass is finite by local finiteness and positive
by nonvanishing on the finite quotient. Scaling the Haar measure on \(Z\)
by its reciprocal changes the quotient measure to counting measure by
`IsCompatible.smul_ambient`. This is the construction in `Counting.exists_count`.

Commutativity gives right invariance of all the subgroup measures. Applying
the Weil formula separately to \(H\backslash G\) and \(Z\backslash G\)
now gives `Counting.Pair`. The original measure on \(H\) is unchanged, so
it can also be used for comparisons with other groups.
