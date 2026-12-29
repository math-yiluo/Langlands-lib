# A conditional induction step for the global nonstandard comparison

`NonstandardInductionStatement` combines the comparison on the auxiliary
twisted datum with change of places. It concerns Mœglin–Waldspurger,
vol. 2, VI.5.6 and VI.5.8, pp. 697–699 and 703–704, and VII.9, pp. 923–932.

Fix one family `M` of presentations over all number fields, nonstandard
triples and good finite sets of places. Each presentation uses the two
ordinary groups, their coefficients `Ordinary.unipotent` at the identity
class, charts for exponential descent and a specialization of the triple
at each place. `GoodPlaces` includes the archimedean places and requires
unramified groups, the two strict residual characteristic bounds and unit
root factors away from the set. Write \(N(T)\) for `inductionBound T`.
The strict hypothesis `M.Below n` gives tensor correspondence for this
family whenever \(N(T)<n\), over every number field and at every good set.

## The step

For \(N(T)=n\) and a good set \(V\), let \(R_0\) be the presentation
selected by `M`. Assume `AuxiliaryData` for it. Then `Conclusion` gives
correspondence, uniqueness of the local identifications and of each
realizing tensor, and transport of the first tensor to the second by the
product of the local identifications. Every represented functional has
finite stable slices. Evaluations agree both on matching test families
and on the span `germPairs` of matching group germs and null pairs.

If these inputs are available for the entire layer \(N(T)=n\), the strict
hypothesis holds at \(n+1\). In particular one can substitute the first
evaluation for the second in any finite weighted sum of `Presentations.Row`
at a common field and set of places, with bounds at most \(n\).

## Geometric inputs

The auxiliary calculation may be made at \(V\) or at a larger finite set
\(S\). At the chosen set the hypotheses of `NonstandardExceptional` include
the two expansions with common smaller terms, the dimension equality,
centre and localization conditions, stability and finite slices for both
coefficients, separation of the branches with trivial component groups,
and the orbital and product test identities. The exceptional VI.5.4 input
is `ExceptionalVI54Statement` of `ExceptionalParameters`, the equality
from the spectral comparison in X.8.5. Stability is required on the two
specified ordinary coefficients, as in the use of the untwisted theorem
in VI.5.5–6.

In the second case `ExpansionTo` requires identification with the
restriction to \(V\), matched additional tests, the two expansions of
VII.9.6 and `ProperExpansion` of `NonstandardChange`. This includes the
covering pushforwards and commutation, the matched splitting and local
geometric data, and the regular Lie identities for the local factors.
Finite slices at \(V\) then follow without a separate hypothesis there.
The assertion is conditional on these geometric inputs. It does not
construct the presentations or show every triple has such auxiliary data.

## Two distinct uses of transfer

In VII.5.9 (1), p. 831, the input from VI.5.6 replaces the evaluation for
\(G'_{\epsilon,\mathrm{SC}}\) by that for \(\bar H_{\mathrm{SC}}\) on
corresponding germs. The common multiplier \(C(\tilde G)|W^{\bar H}|\)
from VII.5.8 (4) stays outside this substitution. The row formulation
assumes membership of the descended pair in `germPairs`. In VII.9.7 the
maximal term is kept as a discrepancy until it vanishes. Only the smaller
triples are available for substitution in deriving that vanishing.

The regular Lie input here is `Langlands.Endoscopy.Weighted.PairedRegularIdentity`
from `PairedRegularIdentity`, the comparison used directly in VII.9.2,
p. 924, citing [80], Conjecture 3.7. The coefficient multiplies the second
evaluation. MW vol. 1, II.4.4, p. 304 states the twisted local weighted
fundamental lemma on stable geometric distributions and invokes [80],
Theorem 3.8 on strongly regular semisimple support. That argument extends
the regular identity by local germs, as in the `Endoscopy.Weighted.UnitExtension`
framework. II.4.4 makes no use of the global unipotent comparison.
