# Reducibility of a product of two quasicuspidal genuine representations

Module `Langlands.Covering.KazhdanPatterson.KPTwoBlockCuspidalReducibilityProof`.

This module proves `KPTwoBlockCuspidalReducibilityStatement`, Renard's Theorem VII.1.3 for the covered Levi of a two-block shape of the Kazhdan–Patterson covers `G s` of `GL_s(F)`. The statement concerns irreducible quasicuspidal genuine representations `ρ₁, ρ₂` of `G r₁`, `G r₂`, and a genuine representation `τ` of the covered Levi of `Shahidi.twoBlocks r₁ r₂` that is a metaplectic tensor product of them (`IsGenuineMetaplecticTensorProduct`). If the normalized induction `kpNormalizedInduction` of `τ` is reducible, then `r₁ = r₂`. Moreover, there are:
- an element `g` of the cover that normalizes the covered Levi without lying in it;
- real exponents `a`;
- a linear automorphism `T` of `τ` with `T(τ(x) v) = (∏ i, |det x_i| ^ a i) • τ(g x g⁻¹)(T v)`.

## Declarations

- `kpRootShape_erase_length` and `kpRootShape_erase_size`: the standard shape `kpRootShape r (univ.erase a)` has two blocks, of sizes `a + 1` and `r - 1 - a`.
- `kpRootShape_erase_eq_twoBlocks`: for `0 < r₁, r₂` and `a + 1 = r₁`, the shape `kpRootShape (r₁ + r₂) (univ.erase a)` is `Shahidi.twoBlocks r₁ r₂`.
- `exists_uniformizingElement_pow_abs`: for `n ≠ 0` there is a uniformizing element `ϖ` with `ϖ ^ n ≠ 1` and `0 < |ϖ ^ n| < 1` for the normalized absolute value.
- `kpTwoBlock_reducible_of_shape`: Renard VII.1.3 for a genuine representation `V` (`KPGenuineLeviSmoothRep`) of the covered Levi of a block shape `B = kpRootShape r (univ.erase a)`. Let `V` be irreducible and quasicuspidal (`IsKPLeviQuasicuspidal`), and let `ϖ` be as above. If `(kpNormalizedInduction σ D hn ε B).obj V` is reducible, then `2 (a + 1) = r`. Moreover, there are `g` normalizing the covered Levi `leviPreimage B σ` without lying in it, exponents `β`, and a linear automorphism `T` of `V` with `T (V x v) = χ_β(x) • V (g x g⁻¹) (T v)`.
- `kpTwoBlockCuspidalReducibility : KPTwoBlockCuspidalReducibilityStatement.{u}`.

## Proofs

`kpRootShape_erase_eq_twoBlocks` compares the lengths and block sizes (`GeneralLinear.BlockShape.ext_of_size`), using the block sizes of `maximalShape` from `CoverTwoBlockJacquetValues`.

`exists_uniformizingElement_pow_abs` takes the uniformizer `LocalField.uniformizer F`. It is a uniformizing element by the argument of `haarAbsoluteValueComparison` (module `HarmonicAnalysis.HaarAbsoluteValueComparison`). Its normalized absolute value is `q⁻¹` with `q > 1` the residue cardinality, so `|ϖ ^ n| = q⁻ⁿ` lies strictly between `0` and `1`. In particular `ϖ ^ n ≠ 1`.

For `kpTwoBlock_reducible_of_shape`, write `r = s + 1` and `a = b : Fin s`, so that `B` is `maximalShape b`. The steps are as follows.
- `exists_kpLeviCentralCharacter` gives the central character of `V`. `exists_coveredLeviBlockRealPower_unitaryCentralCharacter` gives exponents `α` such that the twist of `V` by `χ_α` has a unitary central character.
- Choose `t` with `(s + 1) t = (b + 1) α₁ + (s - b) α₂`. Let `W` be the twist of `V` by the constant exponents `t` (`coveredLeviBlockRealPowerTwist`), and put `α' = α - t`. Since `χ_{α'} χ_t = χ_α`, the twist of `W` by `χ_{α'}` is the twist of `V` by `χ_α`. So it has a unitary central character, and `(b + 1) α'₁ + (s - b) α'₂ = 0`.
- `W` is irreducible. It is cuspidal by `isKPStandardCuspidal_of_isKPLeviQuasicuspidal` and `isKPStandardCuspidal_twist`, since `χ_t` is trivial on the standard radicals.
- Its induction `i(W)` to the covered Levi of all simple roots is reducible. Indeed, `kpNormalizedInduction_isIrreducible_blockRealPowerTwist_const_iff` relates the irreducibility of the inductions of `W` and `V`, and `kpNormalizedInductionWholeLeviIso` identifies the induction of `W` with `i(W)`.
- `kpTwoBlock_reducible_core` applied to `W` gives `b + 1 = s - b`, an element `g`, exponents `β` and `T` for `W`.
- The constant twist `χ_t` is `kpRealPowerCharacter` of the whole cover restricted to the Levi (`coveredLeviBlockRealPowerCharacter_const`). So `χ_t(g x g⁻¹) = χ_t(x)`. Cancelling `χ_t(x)` in the relation for `W` gives the relation for `V`.

For `kpTwoBlockCuspidalReducibility`, the steps are as follows.
- `τ` is quasicuspidal on the covered Levi by `kpMetaplecticTensor_quasicuspidal`, since both factors `ρ₁, ρ₂` are quasicuspidal.
- With `a = r₁ - 1`, `kpRootShape_erase_eq_twoBlocks` identifies `Shahidi.twoBlocks r₁ r₂` with `kpRootShape (r₁ + r₂) (univ.erase a)`.
- `kpTwoBlock_reducible_of_shape`, with the uniformizing element of `exists_uniformizingElement_pow_abs`, gives `2 r₁ = r₁ + r₂`, hence `r₁ = r₂`, and the required `g`, exponents and `T`. Its character is the product `∏ i, |det x_i| ^ a i` of the statement (`coe_coveredLeviBlockRealPowerCharacter`).

## Sources

Renard, *Représentations des groupes réductifs p-adiques* (French version of 9 July 2026), Theorem VII.1.3 and its proof, printed pp. 224–226. The proof begins by twisting with an unramified character of `G` so that the central character of `i_P^G ρ` becomes unitary, which is the role of the constant twist `χ_t` here. Kaplan, Lapid and Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Proposition 6.10 and its proof, printed p. 1081, apply Renard's VII.1.3 to the covered Levi of two blocks in the form of `KPTwoBlockCuspidalReducibilityStatement`.
