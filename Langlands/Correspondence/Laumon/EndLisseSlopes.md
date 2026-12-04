# Slopes of lisse sheaves on the punctured end traits

Module `Langlands.Correspondence.Laumon.EndLisseSlopes`.

For an arithmetic lisse `ℚ̄_ℓ`-sheaf `W` on a punctured end trait `Spec (endField k)` over a
finite field `k`, Laumon's slope decomposition `V = ⊕_λ V_λ` and Swan conductor
`s(V) = Σ_λ λ · dim V_λ` (Laumon 1987, (2.1.2.2)–(2.1.2.5), p. 152) are taken, as in
`localFourierInputSlopes` of the module `LocalFourierSlopeVanishing`, for the monodromy of `W`
restricted to the absolute Galois group of `LaurentSeries k` along `completionRestriction k`.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## Definitions

- `endCompletedMonodromy W`: the monodromy representation of `W`, restricted along
  `completionRestriction k` (`FiniteRepresentation.restrict`).
- `endCompletedRep W`: the same representation bundled on the stalk itself, and
  `endCompletedRepEquiv W` the identity equivalence between the two bundlings. In both, an element
  `σ` of the absolute Galois group of `LaurentSeries k` acts on the stalk of `W` as
  `completionRestriction k σ` does in the monodromy `fieldMonodromy` of `W`.
- `endSlopeDim W μ`: the dimension of the slope-`μ` summand `slopeSummand` of
  `endCompletedMonodromy W`; `endSlopeDim_eq_rep` computes it on `endCompletedRep W`.

## Results

For `ℓ` different from the characteristic of `k`:

- `isLadicContinuous_endCompletedRep` and `isLadicDefinedOverFiniteExtension_endCompletedRep`:
  the restricted monodromy is continuous and has a finite model (first clause of
  `ladicFieldMonodromyStatement`, continuity of `completionRestriction k` from
  `henselianCompletionGalois`, and restriction along a homomorphism).
- `natCast_ne_zero_residue_endCompletion`: `ℓ` is nonzero in the residue field of
  `LaurentSeries k`.
- `endSlopes_exact`: the slopes are finite in number, the summands form an internal direct sum and
  are stable under the Galois group of `LaurentSeries k` (clauses of `slopesExact`).
- `endSlopeDim_support_finite`, `rank_eq_finsum_endSlopeDim` and `rank_eq_sum_endSlopeDim`: the
  slope dimensions have finite support and add up to the rank (`finrank_eq_finsum_of_isInternal`).
- `ladicSwan_endCompletedMonodromy` and `ladicSwan_eq_sum_endSlopeDim`: the Swan conductor is
  `Σ_μ μ · endSlopeDim W μ`, by the definition `ladicSwan`; `ladicSwan_eq_of_endSlopeDim_eq`: lisse
  sheaves with the same slope dimensions have the same Swan conductor.
- `endSlopeDim_of_equiv`: equivalent monodromy representations have the same slope dimensions
  (`finrank_slopeSummand_of_equiv` after restriction).
- `endLisseSlopesLessThanOne_iff`: a lisse sheaf at the dual infinity has all slopes `< 1`
  (`endLisseSlopesLessThanOne` of the module `LocalFourierInverse`) exactly when its slope
  dimensions vanish from `1` on.

## The part of slopes below `c` as a retract

`exists_endLisseSlopeRetract W c` gives a lisse sheaf `W'` with `i : W' ⟶ W`, `p : W ⟶ W'`,
`i ≫ p = 𝟙`, whose slope dimensions are those of `W` below `c` and vanish from `c` on. This is the
summand `⊕_{λ < c} V_λ` of Laumon's decomposition, realized as a lisse sheaf.

Proof. Put `U = ⨆_{μ < c} V_μ` and `U' = ⨆_{μ ≥ c} V_μ`. They are complementary: disjoint by
independence of the summands (`iSupIndep.disjoint_biSup_biSup`) and spanning since the summands
span (`iSup_split`). Each summand is stable under the Galois group of `LaurentSeries k`, and
`completionRestriction k` is bijective (`henselianCompletionGalois`), so `U` and `U'` are stable
under the Galois group of the end field. `exists_fieldLisseRetract` of the module
`FieldLisseMorphisms` gives `i` and `p`. The stalk maps of `i` and `p` are intertwiners of the
restricted monodromies (`endCompletedIntertwining`), so they map slope summands into slope summands
(`slopeSummand_map_le`). The linear algebra is `finrank_slopeSummand_of_retract`: for `μ < c` the
summand `V_μ` lies in `U`, the image of `i`, and `p` maps it back, so `i` maps the slope-`μ`
summand of `W'` onto `V_μ`; for `μ ≥ c` the image of that summand lies in `V_μ ∩ U ⊆ U' ∩ U = 0`.
The lemma is stated for any group `H` mapping to the Galois group of a nonarchimedean local field.
