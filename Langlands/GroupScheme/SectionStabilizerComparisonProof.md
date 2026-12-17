# Comparison over the orbit of a section

`sectionStabilizerComparison` proves `SectionStabilizerComparisonStatement`.
It takes \(J=\epsilon^*I\) as in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §2.1, p. 30, after Lemma 2.1.1. With this choice it
suffices to compare each point with the section over its invariant.

The factorization \(G\times_S C\xrightarrow{p}R\xrightarrow{i}Z\)
makes the section orbit smooth. The pullback square used in
`smooth_sectionStabilizer` gives smoothness of \(J\).
Separatedness of \(Z/S\) makes the inclusion \(J\to G\times_S C\)
closed. Since \(G/S\) is separated, so is \(J/C\). Smoothness implies
flatness, and `isCommMonObj_of_schematicBaseChange` now gives commutativity
of \(J\) from the specified quasi-compact schematically dominant base change.

The first projection of \(G\times_S C\), viewed over \(R\), carries the
section at the invariant of \(ip\) to \(ip\). Indeed the invariant
is the second projection, by `sectionOrbit_comp`. This gives
`exists_carries_sectionOrbit`. Commutativity transfers from the
pullback of \(J\) to the direct stabilizer of the section point
by `sectionFibreIso`. Thus `stabilizerDescent` applies to the fpqc
cover \(p\). Composing the resulting isomorphism with `sectionFibreIso`
gives the comparison of `IsSectionTransport`. Precomposing any such
comparison with the inverse of `sectionFibreIso` reduces uniqueness
to the same descent theorem.

Smoothness and commutativity of the stabilizer along \(i\) follow
from base change and this isomorphism.
