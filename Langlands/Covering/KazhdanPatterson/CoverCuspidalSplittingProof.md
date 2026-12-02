# Cuspidal exclusion and quotient extraction inside covered standard Levis

The theorem `Langlands.KazhdanPatterson.kpLeviCuspidalSplitting` proves
`KPLeviCuspidalSplittingStatement.{u}` for the covered standard Levi
\(\widetilde M_K\) of each central cover in
`Langlands.Covering.KazhdanPatterson.CoverCuspidalInputStatements`.

- For `J' ⊂ K` and any smooth representation `θ` of \(\widetilde M_{J'}\),
  an irreducible cuspidal representation of \(\widetilde M_K\) cannot be a
  subquotient of `(kpLeviInduction σ D hn hJ'K.subset).obj θ`.
- If `X` has finite length and `ω` is an irreducible cuspidal subquotient of
  `X`, there is a surjective intertwiner `X ⟶ ω`.

Both clauses use `kpLeviHarishChandraForward`. It gives compact support
of the smooth-dual coefficients of a cuspidal representation on the
determinant-unit subgroup \(\widetilde H_K\), defined by
`kpLeviDeterminantUnit σ K`.

## Exclusion from induction

The exclusion is `not_isSubquotient_kpLeviInduction`.
The covered relative parabolic has semidirect factors
\(\widetilde M_{J'}\) and \(\widetilde U_{J'}\cap\widetilde M_K\), viewed
as subgroups of \(\widetilde M_K\). The latter is closed and is a limit of
compact subgroups, so the modulus restricts trivially to it. It lies in
\(\widetilde H_K\) because every compact subgroup of \(\widetilde M_K\)
does. Every element of \(\widetilde M_K\) is a product of an element
of the relative parabolic and an element of \(\widetilde H_K\).
Indeed, a lift of a diagonal matrix with the same block determinants
supplies the parabolic factor. These facts are proved in
`Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure`.

The compact restriction of a cuspidal representation `τ` is projective
by `CompactCoefficient.projective_of_compactCoefficients`.
Cuspidality makes the normalized Jacquet quotient a subsingleton,
so `Jacquet.Localization.mk_eq_zero` places every vector in the untwisted
radical relation subspace. The proof applies
`Aubert.General.not_isSubquotient_normalizedInduction_of_projective_restriction`
to this projective restriction and these relations. The inducing
representation is transported to the Levi subgroup of \(\widetilde M_K\)
using `Aubert.General.subgroupOfContinuousEquiv`. The generic argument
uses projectivity to lift a hypothetical subquotient into the induced
space over \(\widetilde H_K\). Its evaluation at the identity vanishes on
the radical relations, and parabolic covariance propagates this
vanishing to the full group.

## Quotient extraction

The quotient conclusion is `exists_surjective_of_isSubquotient_kpLevi`.
Renard's central character theorem `Renard.Smooth.centralCharacter`
applies to the irreducible `ω` because the covered Levi is locally
compact, Hausdorff, totally disconnected and σ-compact. The subgroup
\(\widetilde H_K\) is open and normal, and together with the center of
\(\widetilde M_K\) it generates a finite-index subgroup. The compact
coefficients of `ω` on \(\widetilde H_K\) and these structural properties
give the hypotheses of
`CentralCharacterQuotient.exists_surjective_of_compactRestriction`.
That theorem uses finite length to extract a quotient with the central
character of `ω`, where projectivity and injectivity give the required
surjection.

## Sources

- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive
  p-adic groups. I*, Ann. Sci. ÉNS 10 (1977), 441–472, Theorem 2.4 (a), (b),
  (d), printed p. 447 (`bernstein-zelevinsky-1977-induced-i`). Exclusion is a
  consequence of (a) and (d). The second clause formalizes the analogue at
  finite length of the quotient conclusion of (b).
- E. Kaplan and D. Szpruch, *A note on the representation theory of central
  extensions of reductive p-adic groups*, Comm. Algebra 51 (2023), 4363–4371,
  §3, printed p. 4368 (`kaplan-szpruch-2023-central-extensions`). The cover
  results there include the cuspidal quotient conclusion and the
  Harish-Chandra characterization used in both clauses.
