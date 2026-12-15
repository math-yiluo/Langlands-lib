# Comparing two discrete word expansions

`KPDiscreteWordComparisonStatement` is an internal reduction combining
ordinary spectral grouping, signed Hecke moments and separation of
archimedean traces. Fix finitely many exceptional places, a place outside
that set and a Hermitian pair at each outside place. The ordinary indices
carry isobaric data with the prescribed parameters. The set `s` consists
of the ordinary indices with the reference traces and determinants, and
`L` consists of the data attached to members of `s`.

For each real label, finite test and smooth compactly supported manifold
test, suppose there are two discrete word expansions whose difference is
`LineTrace`. The first has a specified injection indexing its reference
fibre on the weight support. Its weights there are finite factors times
positive traces at the indicated label and vanish at other labels. On
the ordinary side the same prescription, including a phase of modulus
one, is imposed on the **total** weight over `s` for every member of `L`.
An empty `L` imposes no such equality. `KPManifoldTraceFactor` requires
an irreducible continuous unitary action for each index, with the trace
function given by the trace-class square of the integrated test action.

The conclusions are `KPCommonLinearSpectrum K L` and the discrete square
comparison for the finite factors. In particular, the word expansions,
their discrepancy and the two trace identifications are hypotheses.
