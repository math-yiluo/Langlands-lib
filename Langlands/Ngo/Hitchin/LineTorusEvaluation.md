# Evaluation of the twisted centralizer in arbitrary cameral frames

`Langlands.Ngo.Hitchin.LineTorusEvaluationStatement` states a derived step
in the comparison of cocharacter maps in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), Proposition 5.5.1,
p. 98. The relevant geometric construction is the map $J_a\to J_a^\flat$
preceding Corollary 4.8.1 on p. 68. To evaluate a section on a sheet of
the normalized cover as in [TorusEvaluation](TorusEvaluation.md), one
needs character values even when the lift meets the ramification locus.

Start with a cameral evaluation `e` that identifies the group with the
torus in every regular frame. Let `H₀` be a regular chart for the line
twist by `D`. The hypothesis `IsLineTwist` says that in a trivialization
of `D`, `H₀` evaluates the untwisted group coordinate using `e`. This is
the local identity in [CameralLineChart](CameralLineChart.md).

Change the curve by a map `q`, pull back the chart and take a parameter
`a` on the resulting family. Suppose the pulled back toral map and group
are flat, the outer cover is étale, and the regular open of the family
has quasi-compact, scheme-theoretically dominant inclusion. Assume the
regular chart obeys the deck transformation law for the specified action
and deck sections.

There is a unique `TorusEvaluation` extending this chart and satisfying
that law. On every test over the family, in each pair of toral lift and
outer frame, this gives a homomorphism from points of the specialized
group to characters of the lattice with values in global units. The
homomorphisms commute with pullback to every further test. Invertibility
of these homomorphisms is required only on the regular open. The density
hypothesis concerns the family itself. Individual tests may lie entirely
over the complement of that open.

This statement isolates evaluation before passage to fixed points. It
does not identify the fixed group with a Néron model or compute Picard
components.
