# Reduction of the well-definedness of the local terms to local inputs

Module `Langlands.Correspondence.Laumon.LocalTermsReduction`, namespace
`Langlands.Henniart.Laumon`. It imports `Langlands.Correspondence.Laumon.LocalTermsBounds` and
`Langlands.Correspondence.Laumon.LocalTermsInputs`. It proves that the four statements of
`LocalTermsInputs` imply `LocalTermsStatement` (Laumon 1987, (2.2.1), pp. 155–156):

- `localTermsStatement_of_inputs`: `LisseStalkDimensionStatement`,
  `PointCompletionChoiceExistenceStatement`, `CompletionSwanIndependenceStatement` and
  `UnramifiedCompletionSwanStatement` imply `LocalTermsStatement`;
- `localTermsStatement_of_inputStatement`: the same from their conjunction
  `LocalTermsInputStatement`.

Both theorems are in the universe `u` of `LocalTermsStatement`, and they use only the standard
axioms `propext`, `Classical.choice` and `Quot.sound`.

## Proof

Fix `k`, `ℓ` and the curve `X` as in `LocalTermsStatement`. Then `X` is Noetherian: it is locally
Noetherian, being locally of finite type over a field, and quasi-compact. The clauses are proved
as follows.

1. Finite dimension of generic stalks: `finiteDimensional_genericStalk` and
   `isAdicConstructibleSheaf_curveCohomologySheaf`.
2. Finite support of the four sums: `finite_support_finrank_genericStalk`,
   `finite_support_sheafSwan`, `finite_support_stalkDimension` and
   `finite_support_compactCohomologyDimension`.
3. Lisse opens: `exists_isAdicLisseSheaf_curveCohomologySheaf` gives one nonempty open `U₀` on
   which all `𝓗^i K` are lisse.
4. Independence of the lisse open: `sheafSwan_eq_lissePointSwan`.
5. On an open `U` where all `𝓗^i K` are lisse, at a closed point `z ∈ U`: the sums defining
   `r_z(K)` and `r(K)` agree term by term, by `LisseStalkDimensionStatement`. Each term
   `sw_z(𝓗^i K)` of `s_z(K)` equals `lissePointSwan` on `U` (`sheafSwan_eq_lissePointSwan`). That
   value is `completionSwan` for the chosen completion choice, which vanishes by
   `UnramifiedCompletionSwanStatement`, or `0` if there is no choice.
6. Finite support of the total conductor: by step 5 applied to `U₀`,
   `a_z(K) = r(K) + s_z(K) − r_z(K) = 0` at every closed point `z ∈ U₀`. So the closed points with
   `a_z(K) ≠ 0` lie in the preimage of the complement of `U₀`. That complement is finite by
   `finite_compl_of_smoothOfRelativeDimension_one`, and the inclusion of the closed points is
   injective.
7. Completion choices: at a closed point `z`, `PointCompletionChoiceExistenceStatement` gives a
   choice. Then `lissePointSwan X.left ℓ U F z` is `completionSwan` for the chosen choice, which
   equals `completionSwan U ℓ F c.datum` for every choice `c`, by
   `CompletionSwanIndependenceStatement`.
