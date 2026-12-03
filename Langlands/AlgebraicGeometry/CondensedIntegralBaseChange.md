# Pro-étale derived base change along an integral morphism

Let \(f\colon X\to Y\) be integral, and let \(f'\colon X'\to Y'\) be its base change
along \(g\colon Y'\to Y\), with \(g'\colon X'\to X\). The proposition
`Langlands.ProEtale.CondensedIntegralBaseChange` says the canonical exchange
\(Lg^*Rf_*K\to Rf'_*Lg'^*K\) is invertible at every bounded constructible complex
of condensed \(\overline{\mathbf Q}_{\ell}\)-modules on \(X\). The theorem
`isIso_baseChangeMap_app_padicAlgCl_of_isIntegralHom` gives this for prime \(\ell\),
noetherian \(X\), and quasi-compact and quasi-separated \(X',Y,Y'\).

For sheaves of modules over an ordinary commutative ring, the corresponding
derived pro-étale map is invertible on bounded-below complexes of étale origin.
The site comparison `comparison_derivedBaseChangeMap` identifies the exchange at
the pullback of a bounded-below étale complex with the pullback of the étale
exchange. Étale integral base change applies to this latter map. The integral
projection and its base change are quasi-compact and quasi-separated as required
by the comparison.

For \(\mathcal O_E\) with \(E/\mathbf Q_\ell\) finite, a bounded constructible
complex on \(X\) is derived complete. The pullbacks between quasi-compact,
quasi-separated schemes and the derived direct images preserve completeness,
so both endpoints of the exchange are complete. The reduction of the exchange
is identified with the pro-étale exchange of the first derived reduction.
That reduction is bounded constructible of étale origin, so the preceding
comparison applies. Derived Nakayama gives the integral-coefficient exchange.
An integral model and compatibility of the exchange with the two coefficient
extensions \(\mathcal O_E\to E\to\overline{\mathbf Q}_{\ell}\) give the rational result.

The proof uses the pinned `weil-conjectures` results from
`SixFunctors.Integral.BaseChange`, the comparisons used in
`SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.FieldExtension`, and the
integral model theorem from `BaseChangeTheorems.IntegralModelAmbient`, at
`a25955cde4f85f67bef3149a6efc3efe20c22132`. The étale integral morphism theorem
formalizes [Stacks Project, Tag 0EYP](https://stacks.math.columbia.edu/tag/0EYP).
