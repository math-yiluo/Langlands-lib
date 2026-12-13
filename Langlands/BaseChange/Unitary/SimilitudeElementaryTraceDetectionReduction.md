# Detection of unramified principal series by elementary traces: reduction

The module `Langlands.BaseChange.Unitary.SimilitudeElementaryTraceDetectionReduction`
reduces the two detection statements of `SimilitudeElementaryTrace` to the theorem of Borel
and Casselman, applied to the representation in question. The two statements are
`UnramifiedSimilitudeElementaryTraceDetection` and
`UnramifiedSimilitudeTwistedElementaryTraceDetection`, after Labesse, *Fonctions
élémentaires et lemme fondamental pour le changement de base stable*, Duke Math. J. 61
(1990), Props. 4–5, pp. 522–523. The theorem of Borel and Casselman says that an
irreducible admissible representation with a nonzero vector fixed by the standard Iwahori
subgroup is a subquotient of an unramified principal series. Casselman (1980),
Proposition 2.6, printed p. 396, proves it in the stronger form of an embedding.

## Statements

- `ne_bot_of_trace_ne_zero`: an endomorphism of a submodule `X` with nonzero trace forces
  `X ≠ ⊥`. If `X = ⊥`, then `X` is a subsingleton, so the endomorphism is `0` and so is its
  trace.
- `unramifiedSimilitudeElementaryTraceDetection_of_iwahoriPrincipalSeries`. Its binders
  are those of `UnramifiedSimilitudeElementaryTraceDetection p KF JF ρ hρ`, in the same
  order, followed by the hypothesis
  `hBC : ρ.IsIrreducible → fixedVectors ρ D.base.iwahori ≠ ⊥ →
  D.base.IsUnramifiedPrincipalSeriesSubquotient ρ`. It concludes
  `UnramifiedSimilitudeElementaryTraceDetection p KF JF ρ hρ`.
- `unramifiedSimilitudeTwistedElementaryTraceDetection_of_iwahoriPrincipalSeries`. Its
  binders are those of `UnramifiedSimilitudeTwistedElementaryTraceDetection p KL JL ρ hρ A`,
  followed by `hBC` for the upper similitude model `D.upper`. It concludes
  `UnramifiedSimilitudeTwistedElementaryTraceDetection p KL JL ρ hρ A`.

The hypothesis `hBC` is the conclusion of
`SimilitudeIwahoriPrincipalSeriesStatement` (module
`SimilitudeIwahoriPrincipalSeriesStatement`) for the model `D.base` (resp. `D.upper`) and
the representation `ρ`, with the admissibility `hρ` already supplied. Stating it only for
`ρ` keeps the universe levels of the theorem those of the detection statement.

## Proof

Ordinary case. Assume `ρ` irreducible, an elementary trace level, a Levi conjugate
`m (D.base.leviIwahori p.base.shape) m⁻¹` contained in the Levi part
`KF ∩ M` of the level, and a nonzero elementary trace.

1. `unramifiedSimilitudeElementaryTrace` (module `SimilitudeElementaryTraceProof`) writes
   the trace as `p.base.rootDensity` times the trace of the central element on the
   `KF ∩ M`-fixed vectors of the unnormalized Jacquet module. The product is nonzero, so
   the second factor is nonzero (`right_ne_zero_of_mul`), and by `ne_bot_of_trace_ne_zero`
   these fixed vectors are nonzero.
2. `PositiveElementaryParameter.fixedVectors_iwahori_ne_bot` (module
   `SimilitudeIwahoriContraction`) is Jacquet's lemma for the standard Iwahori subgroup.
   With the valuation bound `valuation_base_scalar_lt_one`, it gives
   `fixedVectors ρ D.base.iwahori ≠ ⊥`.
3. `hBC` concludes.

Twisted case. The same argument applies with
`unramifiedSimilitudeTwistedElementaryTrace` (module
`SimilitudeTwistedElementaryTraceProof`). There the trace is taken on the
`JL ∩ M`-fixed vectors. The field `levi_eq : JL ⊓ M = KL ⊓ M` of `IsElementaryTraceLevel`
identifies `JL ∩ M` with `KL ∩ M` as subgroups of the Levi, so the hypothesis on the Levi
part of `KL` applies.
