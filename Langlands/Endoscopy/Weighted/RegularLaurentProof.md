# Regular group comparison from two Lie inputs on one field: proof

The module `Langlands.Endoscopy.Weighted.RegularLaurentProof` proves
[RegularLaurentStatement](RegularLaurent.md) as the theorem
`Langlands.Endoscopy.Weighted.Unramified.regularLaurent`, at the
statement's universes `v w e k a b d s t u z r f`. The proof uses no
axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

The statement is a conditional reduction, and its hypotheses are kept as
they are: weighted facet independence, a field \(F\) of characteristic
zero with residue field \(\kappa\) of characteristic \(p>2\),
`WaldspurgerGood N p`, the two [Laurent inputs](LaurentInputs.md)
`StandardLaurentInput κ N` and `PairedLaurentInput κ N`, and, for every
member `P i` of the family and every regular generator `j`, the existence
of a [`RegularGeometry`](RegularGeometry.md) presentation. The proof is a
specialization of [`regularCover`](RegularCoverProof.md), which proves
[RegularCoverStatement](RegularCover.md), followed by a linearity
argument for the regular span.

## Choice of presentations

The hypothesis only gives `Nonempty (RegularGeometry … U (P i) j N)` for
each pair \((i,j)\). The proof takes `G i j` to be
`Classical.choice` of it. No compatibility between the presentations at
different generators is needed, since `RegularCoverStatement` accepts an
arbitrary family `G`.

## The local Lie equations

`RegularCoverStatement` asks for `(G i j).StandardSource` and
`(G i j).PairedSource` at every \((i,j)\). These come from the two
Laurent inputs by `RegularGeometry.standard_of_laurent` and
`RegularGeometry.paired_of_laurent` of
[LaurentInputs](LaurentInputs.md): in the excluded and ramified
alternatives both sources are trivial, and in the compact alternative
the equations of the local models and of each induced model are the
Laurent inputs applied at the rank bounds recorded in the compact data.

## Application of the cover reduction

`regularCover`, at the same universes, is applied to
`coverReduction_proof` (a proof of `CoverReductionStatement`, from
[CoverReductionProof](CoverReductionProof.md)), `coverTorusMeasures` (a
proof of `CoverTorusMeasuresStatement`, from
[CoverTorusMeasuresProof](CoverTorusMeasuresProof.md)), weighted facet
independence, \(U\), \(N\), \(2<p\), `WaldspurgerGood N p`, the family
`P`, the presentations `G` and the two families of local equations. It
returns the first three parts of the conclusion:

* the identity `RegularSupportIdentity` of the endoscopic and
  transferred sums at every regular generator;
* a comparison `h i : (P i).Comparison` for each member, with
  `RegularData.OnRegular` for the family of regular data
  `(P i).toRegular (h i)`;
* for each \(i\) and regular generator \(j\), the two evaluation
  identities: the endoscopic linear form at `(P i).B.eval j` is the
  endoscopic sum at \(j\), and the transferred linear form at
  `(P i).B.eval j` is the transferred sum at \(j\).

## Equality on the regular span

For a fixed \(i\) the two linear forms
`((P i).toRegular (h i)).endoscopic` and
`((P i).toRegular (h i)).transferred` agree at `(P i).B.eval j` for each
regular generator \(j\): the first evaluation identity, the identity of
sums at \(j\) and the reversed second evaluation identity give the
chain
\[
  \text{endoscopic}(\operatorname{eval} j) = \text{endoscopic sum at } j
  = \text{transferred sum at } j = \text{transferred}(\operatorname{eval} j).
\]
`eq_of_mem_regularSpan` of
[EquisingularComparisonProof](EquisingularComparisonProof.md) states
that two \(\mathbb C\)-linear maps agreeing on the generators
\(\operatorname{eval}(j)\), \(j\in U\), agree on
`regularSpan A U`, the complex span of these generators
(`LinearMap.eqOn_span`). With \(U\) the set of regular generators
`(P i).L.rows.regular` it gives the last part of the conclusion: the two
linear forms agree on every \(\delta\) in
`regularSpan (P i).B (P i).L.rows.regular`.
