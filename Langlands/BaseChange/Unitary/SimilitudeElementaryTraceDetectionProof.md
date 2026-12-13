# Proof of the detection of unramified principal series by the elementary trace

`Langlands.BaseChange.Unitary.unramifiedSimilitudeElementaryTraceDetection` proves
`Langlands.BaseChange.Unitary.UnramifiedSimilitudeElementaryTraceDetection p KF JF ρ hρ` of
the module `Langlands.BaseChange.Unitary.SimilitudeElementaryTrace` for all values of its
parameters. The parameters are a characteristic-zero nonarchimedean local field `F`,
`n ≠ 0`, an unramified similitude datum `D`, a parameter
`p : SimilitudeElementaryParameter D`, levels `KF JF` of the base similitude group, and an
admissible representation `ρ` of `D.base.G`. The proof adds no hypotheses.

## Proof

The reduction in `Langlands.BaseChange.Unitary.SimilitudeElementaryTraceDetectionReduction`
uses the Borel–Casselman theorem for `D.base`. We supply this hypothesis with
`similitudeIwahoriPrincipalSeries D.base ρ hρ` from
`Langlands.BaseChange.Unitary.SimilitudeIwahoriPrincipalSeriesProof`.
It states that an irreducible representation `ρ` with
`fixedVectors ρ D.base.iwahori ≠ ⊥` satisfies `D.base.IsUnramifiedPrincipalSeriesSubquotient ρ`.

A nonzero elementary trace makes the trace of the Jacquet
action nonzero, by the elementary trace formula `unramifiedSimilitudeElementaryTrace`.
Then the fixed vectors of the Jacquet module under the Levi level are nonzero. The Levi
level contains a Levi conjugate of the standard Iwahori subgroup of the Levi. Jacquet's
lemma for the standard Iwahori subgroup (`PositiveElementaryParameter.fixedVectors_iwahori_ne_bot`
of `SimilitudeIwahoriContraction`) then gives a nonzero vector fixed by `D.base.iwahori`.

## Provenance

This is the ordinary case of Proposition 5 of J.-P. Labesse, *Fonctions élémentaires et
lemme fondamental pour le changement de base stable*, Duke Math. J. 61 (1990), §3,
printed p. 523. The route through Jacquet's lemma and the theorem of Borel and Casselman is
described in `SimilitudeElementaryTraceDetectionReduction.md`.
