# Proof of the detection of unramified principal series by the twisted elementary trace

`Langlands.BaseChange.Unitary.unramifiedSimilitudeTwistedElementaryTraceDetection` proves
`Langlands.BaseChange.Unitary.UnramifiedSimilitudeTwistedElementaryTraceDetection p KL JL ρ hρ A`
of the module `Langlands.BaseChange.Unitary.SimilitudeElementaryTrace` for all values of
its parameters. The parameters are a characteristic-zero nonarchimedean local field `F`,
`n ≠ 0`, an unramified similitude datum `D`, a parameter
`p : SimilitudeElementaryParameter D`, levels `KL JL` of the upper similitude group, an
admissible representation `ρ` of `D.upper.G`, and an intertwiner `A` from `ρ` to
`ρ ∘ D.action`. The proof adds no hypotheses.

## Proof

The reduction in `Langlands.BaseChange.Unitary.SimilitudeElementaryTraceDetectionReduction`
uses the Borel–Casselman theorem for `D.upper`. We supply this hypothesis with
`similitudeIwahoriPrincipalSeries D.upper ρ hρ` from
`Langlands.BaseChange.Unitary.SimilitudeIwahoriPrincipalSeriesProof`.
It states that an irreducible representation `ρ` with
`fixedVectors ρ D.upper.iwahori ≠ ⊥` satisfies
`D.upper.IsUnramifiedPrincipalSeriesSubquotient ρ`.

A nonzero twisted elementary trace makes the trace of the
twisted Jacquet action nonzero, by the twisted elementary trace formula
`unramifiedSimilitudeTwistedElementaryTrace`. Then the fixed vectors of the Jacquet module
under `JL ∩ M` are nonzero. The level hypothesis `IsElementaryTraceLevel` identifies
`JL ∩ M` with `KL ∩ M`, which contains a Levi conjugate of the standard Iwahori subgroup of
the Levi. Jacquet's lemma for the standard Iwahori subgroup
(`PositiveElementaryParameter.fixedVectors_iwahori_ne_bot` of `SimilitudeIwahoriContraction`)
then gives a nonzero vector fixed by `D.upper.iwahori`. The intertwiner `A` enters only
through the trace formula.

## Provenance

This is the twisted case of Proposition 5 of J.-P. Labesse, *Fonctions élémentaires et
lemme fondamental pour le changement de base stable*, Duke Math. J. 61 (1990), §3,
printed p. 523. The route through Jacquet's lemma and the theorem of Borel and Casselman is
described in `SimilitudeElementaryTraceDetectionReduction.md`.
