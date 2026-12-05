# Specialization of intertwiners on fixed vectors for covers of `GL_r`

The module `Langlands.Covering.KazhdanPatterson.KPOppositeHeckeSpecializationProof` proves
`kpOppositeHeckeSpecialization : KPOppositeHeckeSpecializationStatement`. The statement is in
`Langlands.Covering.KazhdanPatterson.KPOppositeFamilyInputStatements`.

Let `F` be a nonarchimedean local field, `σ` a central cocycle on `GL_r(F)` with values in the
`n`-th roots of unity, `n` invertible in `F`, with a local splitting topology `D`. Let `τ` be an
admissible genuine representation of the covered Levi of a block shape `B`, `a₁, …, a_k`
integers, and `K` a compact open subgroup of the cover. Let `τ_s` be the twist of `τ` by
`x ↦ ∏ᵢ |det xᵢ|^(s aᵢ)`, and `X_s`, `Y_s` its normalized inductions along the opposite and
the standard parabolic. If for infinitely many real `s` some intertwiner `X_s → Y_s` is nonzero
on a `K`-fixed vector, then for every `s` some nonzero linear map `X_s^K → Y_s^K` commutes with
the operators `v ↦ e_K (g v)` for all `g` in the cover.

## The twist as an unramified family

Write `q` for the residue cardinality `LocalField.residueCardinality F`.

- `valuationExponent F : Fˣ →* Multiplicative ℤ` is `x ↦ log v(x)`, with `v` the normalized
  valuation `FML.normalizedMultiplicativeValuation F`. Then
  `residueNormalizedAbsoluteValue_units` states `|x| = q ^ e(x)` for the residue-normalized
  absolute value, by `LocalField.residueNormalizedAbsoluteValue_of_ne_zero`.
- `residuePowerUnit F s` is the complex unit `q ^ s`. By `one_lt_residueCardinality_real`,
  `q > 1`. So `s ↦ q ^ s` is injective (`residuePowerUnit_injective`), and
  `(q^s)^k = q^(s k)` (`residuePowerUnit_zpow`) and `q^0 = 1` (`residuePowerUnit_zero`).
- `blockValuationLevel σ B a` is the homomorphism `ν(x) = ∑ᵢ aᵢ e(det xᵢ)` on the Levi
  preimage, where `xᵢ` are the diagonal blocks of the image of `x`
  (`coveredLeviBlockProjection`). It is defined for any coefficient group of the cocycle.
- `coveredLeviBlockRealPowerCharacter_zero_mul`: the twist with exponents `0 · aᵢ` is trivial.
- `coe_coveredLeviBlockRealPowerCharacter_mul`: the twist with exponents `s aᵢ` equals
  `(q^s)^(ν x)` times the twist with exponents `0 · aᵢ`. With `|det xᵢ| = q^(eᵢ)`, both sides
  equal `q ^ (s ∑ᵢ aᵢ eᵢ)` by `Real.rpow_mul` and `Real.rpow_sum_of_pos`.
- `isOpen_ker_blockValuationLevel`: `ν` has open kernel in the topology of `D`. The kernel of
  the twist with exponents `1 · aᵢ`, which is open by
  `isOpen_ker_coveredLeviBlockRealPowerCharacter`, lies in it. Indeed, if that twist is `1` at
  `x`, then `q ^ (ν x) = q ^ 0`, and injectivity gives `ν x = 0`.

So the characters `ψ_s` of the twists have the form `ψ_s = c_s ^ ν · ψ_0` with
`c_s = q ^ s` injective in `s`. This is the setting of
`Langlands.Representation.Induction.ClosedSemidirectLaurentTwist`.

## Compactness

`kpOppositeParabolic_compactSpace` shows that the quotient of the cover by the covered opposite
parabolic `kpOppositeParabolicTriple σ D hn B` is compact. Conjugation by a lift of the block
reversal matrix maps it to the quotient by the standard parabolic of the reversed shape
(`kpReverse_conj_mem_oppositeParabolic_iff`, `Aubert.General.conjugationLeftQuotientHomeomorph`).
That quotient is compact by `kpParabolic_compactSpace`.

## Proof of the statement

The two inductions are `ClosedSemidirect.Character.normalizedInductionFunctor` of the trivial
character `trivialRadicalCharacter` along `T₁ = kpOppositeParabolicTriple σ D hn B` and
`T₂ = kpParabolicTriple σ D hn B`, applied to the twists `τ ⊗ ψ_s`.

1. Both quotients are compact: `kpOppositeParabolic_compactSpace` and
   `kpParabolic_compactSpace`.
2. Both projections `P → M` are continuous: `continuous_kpParabolicTriple_projection`, and
   `kpOpposite_projection_continuous` with `Triple.isSemidirectDecomposition_projection`.
3. The hypothesis `hν` for `T₁` and `T₂` follows from
   `LaurentTwist.map_eq_one_of_conj_mem`, applied to `ν ∘ projection`. Its kernel is open as
   the preimage of the open kernel of `ν` under the continuous projection, and `P` is closed.
4. The `K`-fixed vectors of the inductions of `τ ⊗ ψ_0` are finite dimensional by
   `LaurentTwist.isAdmissible_normalizedInduction`. Here `τ ⊗ ψ_0` is admissible by
   `SmoothRep.isAdmissible_twist_iff`.
5. `LaurentTwist.exists_ne_zero_commuting_of_infinite`, with the index type `ℝ`, `c = q^s`,
   `ν₁ = ν₂ = ν` and `ψ₁ = ψ₂ = ψ`, gives the conclusion at every `s`.

## Origin

The statement and its proof sketch are in the Markdown of
`Langlands.Covering.KazhdanPatterson.KPOppositeFamilyInputStatements`. They are an internal
replacement for the use of characters in J. Bernstein, P. Deligne and D. Kazhdan, *Trace
Paley–Wiener theorem for reductive p-adic groups*, J. Analyse Math. 47 (1986), Lemma 5.4(iii).
The sketch makes the spaces of `K`-fixed vectors independent of `s` by restricting to a maximal
compact subgroup. The proof here uses the level-function transport of
`Langlands.Representation.Induction.ClosedSemidirectLaurentTwist` instead. The linear algebra
is in `Langlands.LinearAlgebra.LaurentFamilySpecialization`.
