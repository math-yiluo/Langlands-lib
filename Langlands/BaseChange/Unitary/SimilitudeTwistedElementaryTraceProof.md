# Proof of the twisted elementary trace for unramified unitary similitude groups

`Langlands.BaseChange.Unitary.unramifiedSimilitudeTwistedElementaryTrace` proves
`Langlands.BaseChange.Unitary.UnramifiedSimilitudeTwistedElementaryTrace p KL JL ρ hρ A` of
the module `Langlands.BaseChange.Unitary.SimilitudeElementaryTrace` for all values of its
parameters. The parameters are a characteristic-zero nonarchimedean local field `F`,
`n ≠ 0`, an unramified similitude datum `D`, a parameter
`p : SimilitudeElementaryParameter D`, levels `KL JL` of the upper similitude group, an
admissible representation `ρ`, and an intertwiner `A` from `ρ` to `ρ ∘ σ` for the cyclic
action `σ = D.action`. The proof adds no hypotheses.

## Proof

The helper `unramifiedSimilitudeTwistedElementaryTrace_conclusion` takes the hypotheses of
the statement. Here `N`, `M` and `Nbar` are the standard radical, Levi and opposite radical
of the shape `p.upper.shape`, and `t` is `p.upper.t`. The hypotheses are:

- `A ^ D.degree = 1`;
- `IsElementaryTraceLevel KL JL N M Nbar t σ`;
- `σ` is continuous and preserves `Nbar`, `JL`, `N` and `M`;
- the support `elementarySupport KL M t σ` is open.

From them it proves the three conjuncts.

- `Langlands.Jacquet.twistedDistribution_elementaryTest_of_level` of the module
  `Langlands.Representation.Jacquet.ElementaryTraceReduction` applies with the normalized
  Haar measure `D.upper.normalizedHaar`, the central element `p.upper.centralLevi`, the
  automorphism `σ`, the intertwiner `A` and the period `D.degree`, which is positive by
  `D.cyclic.pos`. It gives the finite dimension of the `KL ∩ M`-fixed Jacquet coinvariants.
  It also gives the equality of the twisted trace of `twistedElementaryFunction` with
  `elementaryTraceDensity N M _ _ t` times the trace of `twistedElementaryJacquetAction`
  at level `JL`.
- `SimilitudeModel.elementaryTraceDensity_centralLevi` of the module
  `Langlands.BaseChange.Unitary.SimilitudeRadicalModulus`, applied to the upper model
  `D.upper` and the parameter `p.upper`, identifies that density with
  `p.upper.rootDensity`. This gives the second conjunct and turns the third into the trace
  identity of the statement.

The theorem `unramifiedSimilitudeTwistedElementaryTrace` applies the helper to the
hypotheses in the order of the statement.

## Provenance

This is the twisted case of Proposition 4 of J.-P. Labesse, *Fonctions élémentaires et
lemme fondamental pour le changement de base stable*, Duke Math. J. 61 (1990), §3, p. 522,
for the cyclic action on unramified unitary similitude groups. The twisted trace formula
and the density computation are described in `ElementaryTraceReduction.md` and
`SimilitudeRadicalModulus.md`.
