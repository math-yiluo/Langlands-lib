# Ordinary class matching at the inducing row

The local comparison of Halleck-Dubé, Lemma 16.20, pp. 158–159, uses
corresponding centralizers. Here the identification from
`InducedCentralizerIso` gives a common set of coinvariants for the two
ordinary class indices. The argument concerns rational conjugacy classes
in the respective geometric orbits.

`RootInduction.inducedChart` presents the induced centralizer by precomposing
its embedding with `centralizerIso`. This preserves representability and
maximality. The new chart uses the original torus and the original class
map from torus cohomology. Composition of the geometric conjugation maps
gives the character formula `inducedChart_character`. Evaluating the
pairing on all characters gives `inducedChart_coroot`.

By `OrdinaryChart.ordinary_index`, each induced class index has a lift in
the induced coroot lattice. The coroot formula transports that lift into
the integral span of the original coroots indexed by $S$
(`inducedChart_lift`). This span is contained in the original Levi coroot
lattice. For a normalized original family the index therefore occurs for a
unique original class (`inducedChart_match`). Given a representative of the
initial parameter, `local_character_of_inducedChart` proves that the weight
of a matching original class is one. Indeed $\kappa$ kills every coroot in
$S$, hence the full span, and `classWeight_of_lift` computes the weight on
the transported lift. These facts do not assert that all original classes
match or that any class contains integral representatives.
