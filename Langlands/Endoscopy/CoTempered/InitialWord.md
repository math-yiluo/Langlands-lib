# From ordered parabolics to a word of induction models

The initial argument of AGIKMS (arXiv:2410.13504v3), Lemma 7.2.2 and
§7.3, printed pp. 122–129, uses the Langlands data of an almost
supercuspidal member. `InitialWordStatement` is a derived step for the
reconstruction of these data on one cuspidal line. It produces
`InitialReconstruction.Word` at a specified label reached by a sequence of
Jacquet cuts. The result is conditional on geometric models of the parabolics.

## Table and degree assumptions

Use the cuspidal slice, product quotient and tensor label statements.
The p-adic field carries the specified topology and valuation. The table
groups are second countable and unimodular. Use standard modules for which
class labels are unchanged by applying the GL dual twice and the family and
degree relation `InitialTower.StandardLevi` holds. Assume unitarity of the
members at good tempered occurrences strictly below the tower cap.

The original table `J` realizes twists of attached unitary supercuspidals.
The reflected table `D` uses the GL pullback by the given bicontinuous field
automorphism followed by inverse transpose. Require the actual Jacquet
counts `N` for `D`. Fix a label `ρ` on the line `b`, of positive table rank,
and use `Q.A b` counting actual inductions with `J.seg b 1`. At that rank
assume the induction topology and the limit of compact subgroups condition
on each listed radical. The starting group of `q` is within the cap and the
group of `a` can be reached from it by `m+y` successive cuts of this rank.

## Comparisons of models

`InitialWord.Models` gives a family of representations of the starting group
with local GL products for transpositions. A nontrivial product with empty
packed part and leading point `i+1` is presented by an opposite induction
starting with the singleton of exponent `−(i+1)` on the dual of `ρ`. For
the initial ordered product use a nested flag for `D`, with `m` cuts at
zero followed by `y` successive negative exponents. Require the final radical
to be a limit of compact subgroups and the induction in stages comparison
at the label `a` when it is on the last group.

When `y > 0` implies `m > 0`, require `Packed` for every smaller standard
module at `a` with nested multisegment and good tempered residual occurrence.
It compares the packed product with outer induction, supplies transitivity
with the smaller opposite induction and the adjacent sorting models, and
identifies a trailing string of zero singletons with `InitialIterated.Stages`
on the original table. The string has length `m−1` if `y > 0` and `m`
otherwise. A string of length zero is allowed.

The resulting `Word` includes the projection for the ordered Jacquet vector
and the multiplicity, finiteness, admissibility and unitarity fields at the
zero suffix. The hypotheses do not require a constituent count for a product
of several inductions or a projection onto the ordered vector.
