# The dual identity for a section given by its pairings

The module `RationalWeakExpansionAuxiliaryGoodIdentity` proves a dual identity for the continued
compact factors. That identity involves a dual family `(u, c, b)` for the average over `Q ∩ K`.
This module removes the family. Let `b̌` be a section of the contragredient's compact picture
whose pairings with all sections are prescribed through the continued positive factor and a
lower test section `t`. Then the continued negative factor of `b̌` pairs with continued positive
factors as `t` does, up to the source gamma. The `b̌` in view is the dual compact chart of the
integral dual of an averaged test functional (module
`RationalWeakExpansionAuxiliaryVectorPairing`).

## Source

Waldspurger, *La formule de Plancherel pour les groupes p-adiques d'après Harish-Chandra*
(2003), `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

- The proof of V.1.1 (4), printed p. 292 (one-based PDF p. 58), computes the Jacquet
  pairing in the nested case from the induced pairing with a dual section supported in
  `P'(Ū' ∩ K)`.

The source does not state these lemmas; they are derived steps of the proof of (4). The
source proves (4) through asymptotics in `a ∈ A_{M'}`. Here the comparison is made at parameters
where the intertwining integrals converge and is then continued in the parameter (module
`RationalWeakExpansionAuxiliaryContinuation`), using the rationality of the intertwining integrals
(Théorème IV.1.1, printed p. 278, one-based PDF p. 44).

## Abstract form

`pairing_eq_of_dualFamily`: let `S`, `Sd`, `W`, `Wd` be complex vector spaces with bilinear maps
`pS : S × Sd → ℂ` and `pW : W × Wd → ℂ` and linear maps `Cp : S → W`, `Cm : Sd → Wd` and
`e : S → S`. Assume that `pS` is nondegenerate in its second argument: `pS s y = 0` for all `s`
forces `y = 0`. Let `(u, c, b)` be finite families with `e s = ∑ⱼ cⱼ(s) uⱼ` and
`pS s bⱼ = cⱼ(s)` for all `s` and `j`. Let `g ∈ ℂ` and `t ∈ Wd` satisfy

`g ∑ⱼ pW (Cp uⱼ) t · pW (Cp v) (Cm bⱼ) = pW (Cp v) t` for every `v ∈ S`.

If `b̌ ∈ Sd` and `c₀ ∈ ℂ` satisfy `pS s b̌ = c₀ pW (Cp (e s)) t` for every `s`, then
`g pW (Cp v) (Cm b̌) = c₀ pW (Cp v) t` for every `v`.

Proof: the vector `c₀ ∑ⱼ pW (Cp uⱼ) t · bⱼ` has the same pairings with every `s` as `b̌`, by
linearity and the two properties of the family, so it equals `b̌` by nondegeneracy. Then the
claim follows from the hypothesis on `g` by linearity.

## The identity for the continued factors

The setting is that of `sum_continuedFactor_dualFamily_of_goodDomain` (module
`RationalWeakExpansionAuxiliaryGoodIdentity`): an irreducible admissible representation `B` of
`M_I(F)`, the compact open subgroups `K` and `Q ≤ K` with the outer test conditions on `Q`, the
lower group `L` with its compact open subgroup `K'`, a smooth functional `x̌` on the conjugate
of `B` fixed under the untwisted action of the Levi projections of `P(ψ₊) ∩ Q`, and a lower
compact-picture section `t` for the pullback of `B^∨`. Its value on the lower test subgroup is
`dualConjugateLinearEquiv … B x̌`, and it vanishes outside the lower test support. The setting
also includes a nonempty open set `D` of good parameters and continued pairs `pp` and `pm` of the
positive and negative factors regular at the auxiliary parameters of `x₀` and `x₀⁻¹`. Their
continued compact factors are `C₊` at `x₀` and `C₋` at `x₀⁻¹`
(`cFactorContinuedOnCompact`). The pairings `⟨·,·⟩_K` and `⟨·,·⟩_{K'}` are
`compactPictureDualPairing`. The map `δ` transports sections for the pullback of `B^∨` to
sections for the smooth dual of the pullback of `B` via `contragredientPullbackIso` and
`compactInductionPictureEquiv`. The map `e` is the average `compactFixedAverage` over `Q ∩ K`,
and `γ` is `RationalDynamicSource.gammaReal (ζ') K hK`.

`pairing_continuedFactor_of_goodDomain`: let `b̌` be a compact-picture section of
`Ind_P^G(B^∨)` and `c₀ ∈ ℂ` with `⟨s, b̌⟩_K = c₀ ⟨C₊ (e s), δ t⟩_{K'}` for every compact-picture
section `s` of `Ind_P^G(B)`. Then for every such section `v`,

`γ⁻¹ ⟨C₊ v, δ (C₋ b̌)⟩_{K'} = c₀ ⟨C₊ v, δ t⟩_{K'}`.

Proof: the space of compact-picture sections fixed by `Q ∩ K` is finite-dimensional because `B`
is admissible (`finiteDimensional_compactFixedVectors`). So `exists_compactFixed_dualFamily`
(module `CompactPictureNondegeneracy`) gives a dual family for `e`. The theorem is
`pairing_eq_of_dualFamily` with `pS` and `pW` the compact-picture pairings
(`compactPictureDualBilin`), `Cp = C₊`, `Cm = δ ∘ C₋` and `g = γ⁻¹`. Nondegeneracy is
`compactPicture_eq_zero_of_pairing_right`, with the continuity of the Levi projection
`continuous_projection_standard`, and the hypothesis on `g` is
`sum_continuedFactor_dualFamily_of_goodDomain`.
