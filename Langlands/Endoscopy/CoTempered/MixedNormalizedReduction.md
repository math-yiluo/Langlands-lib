# The normalized side of the mixed comparison from its inputs

This module derives the induction side `MixedOperators.Normalized` of the mixed comparison
on `GL_N(E)` (AGIKMS, arXiv 2410.13504, proof of Proposition 4.5.2, the realization of the
action on `π_{ψ̂'} × Î_{ψ₀}`) from the input statements of
`Langlands.Endoscopy.CoTempered.MixedPairInputs`. The setting and the notation (`hat`,
`low`, `base`, `sub`, `tgt`, `Î₀`, `j₀`, `ι`, `ext`, the normalizers `a`, `b`) are those of
`MixedNormalizedStatement` in `Langlands.Endoscopy.CoTempered.MixedNormalized`; `θ` is the
pinned twist `glTwist σ`.

## Twisted values are twisted

`MixedOperators.IsReferenceTwistedValue.twisted`: a value `U` of the twisted operator
`I(e) ∘ N_ρ(w) ∘ θ*` normalized by reference blocks `ρ` satisfies
`U ∘ I(g) = I(θ g) ∘ U`. The proof is the computation for `TwistedGL.IsTwistedValue` in
`Langlands.Endoscopy.TwistedGL.MainDiagramProof`: write `U f = Φ (R (P f))` with `P` the
pinned pullback, `R` the normalized value and `Φ = TwistedGL.induceBlocks`. The pullback
`P` intertwines `I ∘ θ` with the induction of the `θ`-pulled-back blocks
(`TwistedGL.repEquiv_apply`), `θ` is an involution (`glTwist_glTwist`), and `R` and `Φ` are
intertwining maps. Only these properties of the three factors are used, so the normalizing
blocks `ρ` play no role.

`MixedOperators.IsPairTwistedValue.twisted` specializes this to the two-block products
`pairModel ha hb h P Q 0 0`, where `IsPairTwistedValue` is `IsReferenceTwistedValue` over
`E` with the transposition of the two blocks.

## The reduction, given the action on `Î₀`

`MixedOperators.normalized_of_middle` assumes the statements
`MixedPairArthurStatement` (A), `MixedMiddleHolomorphyStatement` (B),
`MixedPairNaturalityStatement` (D) and `MixedPairRenormalizationStatement` (E), the data of
`MixedNormalizedStatement`, a self-dual Haar measure `ν` for `ψW`, an Arthur row `tgt₀` of
the one-block family `swapRep (X k)` with a nonsplit extension
`ext₀ : low → Î₀ → tgt₀` whose inclusion is `j₀`, and a linear automorphism `β` of `Î₀` with
`β ∘ Î₀(g) = Î₀(θ g) ∘ β`, `q₀ ∘ β = tgt₀.action ∘ q₀` and `β ∘ j₀ = j₀ ∘ low.action`
(`q₀ = ext₀.q`). It concludes `Nonempty (Normalized ext θ a b sub.action tgt.action)`.
The proof follows the paper:

1. `MixedSign.normalizer_div_extendsAtZero` (module `MixedNormalizedRatio`) gives
   `c₀ = ±1` with `b / a` extending holomorphically to `0` with value `c₀`; in particular
   `c₀ ≠ 0`.
2. `j₀` is injective with image the kernel of `q₀`, since `ext₀` is exact and its inclusion
   is `j₀`. By `MixedOperators.exists_equiv_pairModel` (module `MixedNormalizedExact`) there
   is an isomorphism `τ : tgt ≅ hat × tgt₀` with `τ ∘ ext.q = pairMap q₀`.
3. (B) gives the twisted operator `M` on the middle term `hat × Î₀`, with block actions
   `hat.action` and `β`, normalized by the pair factors of `(hat, tgt₀)`.
4. (A) applied to `(hat, tgt₀, tgt, τ)` gives the twisted operator `U_t` on `hat × tgt₀`
   with `U_t ∘ τ = τ ∘ tgt.action`; applied to `(hat, low, sub, ι)` it gives `U_l` on
   `hat × low` with `U_l ∘ ι = ι ∘ sub.action`.
5. (E) gives the operator `U''` on `hat × low` normalized by the pair factors of
   `(hat, tgt₀)`, with `U'' = c₀ • U_l`.
6. (D) for `f = q₀` (compatible with `β` and `tgt₀.action`) gives
   `pairMap q₀ ∘ M = U_t ∘ pairMap q₀`, and (D) for `f = j₀` (compatible with
   `low.action` and `β`) gives `pairMap j₀ ∘ U'' = M ∘ pairMap j₀`.
7. Hence on the quotient `τ (ext.q (M x)) = U_t (τ (ext.q x)) = τ (tgt.action (ext.q x))`,
   so `ext.q ∘ M = tgt.action ∘ ext.q`; on the submodule
   `M (ext.j x) = pairMap j₀ (U'' (ι x)) = c₀ • pairMap j₀ (ι (sub.action x)) = c₀ • ext.j (sub.action x)`.
8. `MixedOperators.Normalized.ofLift` (module `MixedNormalizedLift`) turns `M`, `c₀`, these
   two identities, the twistedness of `M` (previous section) and the nonvanishing of `a`
   near `0` (`MixedSign.normalizer_eventually_ne_zero`) into the normalized families.

## The assembly

`MixedOperators.mixedNormalized_of_inputs` proves `MixedNormalizedStatement` from the five
statements (A)–(E) of `MixedPairInputs`, from `MixedMiddleStructureStatement` (C) and from
`MixedNormalizedSingleStatement`. Given the data of `MixedNormalizedStatement`:

1. `Langlands.RankinSelberg.HighlyRamified.nonempty_selfDualHaar` gives a self-dual Haar
   measure `ν` for `ψW` on `E`.
2. (C) gives the Arthur row `tgt₀` of `swapRep (X k)` and the extension
   `ext₀ : low → Î₀ → tgt₀` with inclusion `j₀`.
3. `MixedOperators.exists_middle_twist` (module `MixedNormalizedMiddle`) applies
   `MixedNormalizedSingleStatement` to the one-block family `X k` and `ext₀` and gives the
   `θ`-twisted automorphism `β` of `Î₀` with `q₀ ∘ β = tgt₀.action ∘ q₀` and
   `β ∘ j₀ = j₀ ∘ low.action`.
4. `normalized_of_middle` concludes.

`mixedNormalizedReduction` proves `MixedNormalizedReductionStatement` (module
`Langlands.Endoscopy.CoTempered.MixedNormalizedReductionStatement`): it is
`mixedNormalized_of_inputs` with (D) supplied by `mixedPairNaturality` (module
`Langlands.Endoscopy.CoTempered.MixedPairNaturalityProof`).
