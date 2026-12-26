# The initial equation in the direct packet induction

`InitialDirectStatement` gives the implication from `StarComponentInputs`
to [StarDirectModels](StarDirectSteps.md) on the packet system cut at the
degree of the original index. This is the model hypothesis in
[StarDirectApplicationStatement](StarDirectApplication.md). The reduction
is internal to the induction, using the almost supercuspidal calculation
of AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, Lemma 7.2.2 (printed pp. 122–124) and §7.3 (printed
pp. 126–129).

For each packet case with surjective basis and each choice of row labels,
`InitialDirect.Models` supplies a Jacquet table with segment geometry.
For every row matching its operators it gives one choice of parabolics
for all branches. The first model away from the almost supercuspidal
case, the Jacquet recursion and the mixed comparison in case C are
unchanged. In the almost supercuspidal case `InitialDirect.AtRow` requires

* `LocalInputs` for the row, comprising standard realizations of the
  inverse permutation on packet members, fixedness on the discrete
  members specified by `InitialDiscrete`, absent transfer on the
  reduced members, and segment data for lengths at least two,
* negative Jacquet models with the given parabolics and a tower for them,
* [InitialChosen.Routes](InitialChosen.md) on this tower. The selected
  lines include those with a length-one occurrence and, when required
  by the odd good-type case, the line of the inducing block. The
  isolated comparisons use the gaps in the residual parameter and the
  corresponding absent-line case for the inducing block.

The statement assumes row models, constancy of the ambient sign within
a family at fixed degree parity, the cuspidal trace comparison and
coverage of tempered representations in range on the original system.
It also assumes the standard Levi, MVW and admissibility inputs on the
cut system, and the implication from its component inputs to
`InitialDirect.Models`. These are hypotheses of a conditional reduction.
The initial scalar equation itself is a conclusion on the matched row.
