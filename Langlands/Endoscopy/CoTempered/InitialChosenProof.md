# The initial comparison on the chosen Jacquet row

`initialChosen` proves [`InitialChosenStatement`](InitialChosen.md),
a conditional reduction of the initial case of AGIKMS, Lemma 7.2.2 and
§7.3, pp. 122–124 and 126–129. The table and its Jacquet swap stay fixed
throughout. `initialBounded` applied to the separated family spectra and
segment data gives `T.Previous`. The remaining proof assumes almost
supercuspidality on the given parabolics.

## Compatible labels and bounded coverage

`starFieldLabels` gives a trace catalog, tempered labels and segment labels
from the same Weil basis. `initialTableParity` compares lengths on each
line and excludes bad blocks at tempered presentations of a given table
code. The proof rewrites the labels using the equality with `T.L`.
The singleton Weil constituents and the assumed double-dual equality
show that taking the dual twice preserves the segment labels.

`InitialSupport.supported_bounded` uses the action on codes and the
standard Levi condition. The degree of the ambient group equals the
residual degree plus an even nonnegative integer. Hence the residual
degree is at most `cap`, within the given tempered coverage. The family
and parity comparison of signs, together with the cuspidal trace and
field data, provides the required good residual occurrence.

## Passing to the retained induction

For these labels the hypotheses give negative models on the chosen
parabolics, a tower and the routes. `InitialChosen.reconstruct` supplies
[`initialReconstruction`](InitialReconstructionProof.md) with the table
and route data. On a line containing length one, common parity implies
all lengths are odd. A multiplicity of at least two gives the occurrence
needed for the zero-exponent identity. Reconstruction gives the branch
inputs and passes commutation from full induction to the retained columns.

For the inducing parameter, `D.param` turns every length-one block into
a table occurrence. This applies in particular at every gap. On the extra
odd good-type branch, absence of the whole marked line implies absence at
length one. In both cases `initialCut` restricts the required full line
and `initialBounded` gives the supported unitary comparison.

Inverting the retained commutation gives the direction used in
[`initialAlternating`](InitialAlternatingProof.md). Fixed discrete codes
and movement on nonzero isolated columns supply the remaining hypotheses.
A constituent witnesses that its retained column is nonzero, so discarded
columns require no movement or splitting. The resulting rank-one rule,
zero-exponent identities, standard data and field comparisons apply to
[`initialBranchOnSupport`](InitialBranchOnSupportProof.md). Its second
conclusion gives the scalar equation under the almost supercuspidal
hypothesis. Existence of the table, models and routes remains assumed.
