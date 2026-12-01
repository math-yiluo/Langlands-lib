# Local terms of a shifted complex

The module `Langlands.Correspondence.Laumon.CurveLocalTermsShift` proves that the local terms
of Laumon (G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Publ. Math. IHÉS 65 (1987), (2.2.1), p. 155) change by the sign `(-1)ⁿ`
under the shift `K ↦ K[n]`. The local terms are those of the module
`Langlands.Correspondence.Laumon.EulerPoincare`: the generic rank `genericRank`
(`r(K) = Σ_i (-1)^i dim 𝓗^i(K)_η̄`), the stalk rank `stalkRank` (`r_z(K)`), the Swan term
`localSwanTerm` (`s_z(K) = Σ_i (-1)^i sw_z(𝓗^i K)`) and the total conductor `totalConductor`
(`a_z(K) = r(K) + s_z(K) - r_z(K)`). The module proves no statement of the Library. It supplies
lemmas used by `Langlands.Correspondence.Laumon.FourierZeroExtensionReductionProof`.

## Contents

| Declaration | Content |
| --- | --- |
| `finsum_negOnePow_mul_add_int`, `finsum_negOnePow_mul_add_real` | `Σ_i (-1)^i f(n + i) = (-1)ⁿ Σ_j (-1)^j f(j)`, for `f : ℤ → ℤ` and `f : ℤ → ℝ` |
| `finrank_slopeSummand_le_of_iso`, `finrank_slopeSummand_congr` | isomorphic representations have slope summands (`slopeSummand`) of the same dimensions |
| `ladicSwan_congr` | isomorphic representations have the same Swan conductor `ladicSwan` |
| `lisseUpperStarIso` | the pullback `F.upperStar ℓ g ≅ G.upperStar ℓ g` of an isomorphism `F ≅ G` of lisse sheaves |
| `lissePointSwan_congr` | isomorphic lisse sheaves on an open `U` have the same Swan conductor `lissePointSwan` at every point |
| `curveCohomologySheafShiftIso` | `𝓗ᵃ(K[n]) ≅ 𝓗ᵃ'(K)` for `n + a = a'` (`curveCohomologySheaf`) |
| `finrank_genericStalk_congr` | isomorphic sheaves have generic stalks of the same dimension |
| `genericRank_shift` | `r(K[n]) = (-1)ⁿ r(K)` |
| `stalkDimension_shift` | `dim 𝓗ⁱ(K[n])_z̄ = dim 𝓗ⁱ'(K)_z̄` for `n + i = i'` |
| `stalkRank_shift` | `r_z(K[n]) = (-1)ⁿ r_z(K)` |
| `sheafSwan_congr_of_localTerms` | given `LocalTermsStatement`, isomorphic cohomology sheaves have the same Swan term `sheafSwan` |
| `localSwanTerm_shift` | given `LocalTermsStatement`, `s_z(K[n]) = (-1)ⁿ s_z(K)` |
| `totalConductor_shift` | given `LocalTermsStatement`, `a_z(K[n]) = (-1)ⁿ a_z(K)` |

## Proofs

- **Signs.** Multiplying by `(-1)ⁿ`, reindexing by `i ↦ n + i` (`finsum_comp_equiv` with
  `Equiv.addLeft n`) and `(-1)^{n+i} = (-1)ⁿ (-1)^i` (`Int.negOnePow_add`), using
  `(-1)ⁿ (-1)ⁿ = 1`.
- **Slopes.** An isomorphism `A ≅ B` gives a linear equivalence that carries each slope summand
  of `A` into the corresponding slope summand of `B` (`slopeSummand_map_le` of
  `Langlands.Correspondence.Laumon.SlopesProof`). So the dimensions agree in both directions,
  and `ladicSwan`, a sum of slopes times these dimensions, agrees.
- **`lissePointSwan`.** At a point with a chosen completion datum it is `completionSwan`,
  `ladicSwan` of `boundaryMonodromy`, the field monodromy (`fieldMonodromyFunctor`) of the
  pullback of the lisse sheaf to the completion. `lisseUpperStarIso` and `fieldMonodromyFunctor`
  carry an isomorphism of lisse sheaves to an isomorphism of these monodromy representations,
  and `ladicSwan_congr` applies. Without a completion datum both values are `0`.
- **Cohomology sheaves of a shift.** `curveCohomologySheafShiftIso` composes the commutation of
  the inclusion of bounded constructible complexes with shifts, the shift isomorphism of the
  homology functor (`Functor.shiftIso`) and the equivalence between adic sheaves and condensed
  modules (`adicSheafEquivCondensedMod`). `genericRank_shift` follows from it, from
  `finrank_genericStalk_congr` and from the sign lemma. `stalkDimension_shift` uses the shift
  isomorphism of the Weil realization (`weilRealizationShiftIso` of
  `Langlands.Correspondence.Laumon.WeilRealizationOperations`) and
  `WeilComplex.homologySheafShiftIso`. Isomorphic Weil sheaves have isomorphic stalks
  (`WeilSheaf.nonempty_equiv_stalk_of_iso`). `stalkRank_shift` then follows from the sign lemma.
- **Swan terms.** `sheafSwan` of a sheaf is defined with a chosen nonempty open `U` on which the
  sheaf is lisse. For isomorphic sheaves the two choices may differ. `LocalTermsStatement`
  (module `EulerPoincare`) gives, for every complex and every degree `i`, a nonempty open on
  which the `i`-th cohomology sheaf is lisse. It also says that `sheafSwan` of that sheaf is
  `lissePointSwan` computed on any nonempty open where the sheaf is lisse.
  `sheafSwan_congr_of_localTerms` takes such an open for the first sheaf. The
  second sheaf is lisse there too (`IsAdicLisseSheaf.of_iso`), so both Swan terms are computed
  on the same open and agree by `lissePointSwan_congr`. With `curveCohomologySheafShiftIso`
  and the sign lemma this gives `localSwanTerm_shift`, and `totalConductor_shift` combines the
  three shift formulas.
