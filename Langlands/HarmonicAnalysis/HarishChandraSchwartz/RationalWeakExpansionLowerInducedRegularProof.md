# Proof of irreducibility and inequivalence of the lower induced representations

The theorem

```
Langlands.HarishChandraSchwartz.WeakExpansion.lowerInducedRegular :
  LowerInducedRegularStatement hG hi hν I I' hζ sc hs π mu
```

proves the proposition of `RationalWeakExpansionLowerInducedRegular`, with the two
universes `u` (field) and `uV` (carrier of `π`) independent and with no further
hypotheses. The mathematical content is the sentence of the proof of Waldspurger's
Proposition V.1.1 (2003, printed p. 289) that the representations
`I^{M'}_{M'∩s·P} sω` are irreducible and pairwise non-isomorphic at a `G`-regular
`ω`, by Propositions IV.2.2 and III.4.1. The Lean proof uses the Library's dynamic
forms of these two inputs: `normalizedInduction_isIrreducible_of_unitary_regular`
(`DynamicRegularUnitaryInduction`) and
`exists_conjugation_of_normalizedInduction_embedding`
(`DynamicDiscreteSupportConjugacy`), both applied in the ambient group
`M' = lowerAmbient i ν (rootSet i ν I')`.

Notation: `M(F) = standardLeviPoints i ν (rootSet i ν I)`; for a normalizer point
`n` with `n M n⁻¹ ⊂ M'`, `χs` is `lowerCocharacter … ζ n`, `levi χs ⊂ M'(F)` is the
lower Levi, and `e = lowerLeviConjugation … n hn : M(F) ≃ levi χs` satisfies
`j(e m) = n m n⁻¹`, where `j : M'(F) → G(F)` is the point map of
`Standard.leviHom`. `σ = π ⊗ z` and `τ_n = lowerTwistedRepresentation … n hn π z`.

## Auxiliary lemmas

* `exists_linearEquiv_of_normalizerConjugate_equiv` (general groups): if a smooth
  representation `τ` of a subgroup is equivalent to its conjugate
  `normalizerConjugate g τ` by a normalizer element `g`, there is a linear
  automorphism `E` of its space with `E (τ(m) v) = τ(g⁻¹ m g)(E v)`. It is the
  inverse of the given equivalence.
* `lowerTwistedRepresentation_apply`: `τ_n(m') v = σ(e⁻¹ m') v`. This holds by
  unfolding, since the conjugate character is `z ∘ e⁻¹`.

## The key lemma `conjugator_mem_standardLeviPoints`

Let `n₁`, `n₂` be two admissible normalizer points and `z` a regular unitary twist.
Suppose `g ∈ M'(F)` satisfies `x ∈ levi χ₁ ↔ g x g⁻¹ ∈ levi χ₂` for all
`x ∈ M'(F)`, and a linear equivalence `E` between the spaces of `τ_{n₁}` and
`τ_{n₂}` satisfies `E (τ_{n₁}(m) v) = τ_{n₂}(g m g⁻¹)(E v)`. Then
`h = n₂⁻¹ j(g) n₁` lies in `M(F)`.

Proof. For `m ∈ M(F)` the element `e₂⁻¹(g · e₁ m · g⁻¹)` of `M(F)` equals
`h m h⁻¹` in `G(F)`, by the formulas for `j ∘ e` and `e⁻¹`. Hence `h m h⁻¹ ∈ M(F)`.
Conversely, if `h x h⁻¹ ∈ M(F)`, then `y = g⁻¹ · e₂(h x h⁻¹) · g` satisfies
`g y g⁻¹ ∈ levi χ₂`, so `y ∈ levi χ₁`, and `e₁⁻¹ y = x` in `G(F)`; hence
`x ∈ M(F)`. So `h⁻¹` normalizes `M(F)`. By `lowerTwistedRepresentation_apply` the
intertwining property of `E` reads `E (σ(m) v) = σ(h m h⁻¹)(E v)`, so `E⁻¹` is an
equivalence between the conjugate of `σ` by the normalizer element `h⁻¹` and `σ`.
Regularity of `σ` (the hypothesis `z ∈ regularUnitaryTwists`) forces `h⁻¹ ∈ M(F)`,
hence `h ∈ M(F)`.

## Irreducibility

* `mem_lowerLevi_of_conjugate_mem`: if `g ∈ M'(F)` and `n⁻¹ j(g) n ∈ M(F)`, then
  `g ∈ levi χs`. Indeed `g` and `e(n⁻¹ j(g) n)` have the same image under `j`,
  which is injective (`leviRationalPointHomeomorph`).
* `lowerTwistedRepresentation_isNormalizerRegular`: for a regular unitary twist
  `z`, the representation `τ_n` is regular for the normalizer of `levi χs` in
  `M'(F)`. If `g'` normalizes `levi χs` and `τ_n` is equivalent to its conjugate
  by `g'`, the first auxiliary lemma gives `E` with
  `E (τ_n(m) v) = τ_n(g'⁻¹ m g')(E v)`. The key lemma with `n₁ = n₂ = n` and
  `g = g'⁻¹` gives `n⁻¹ j(g'⁻¹) n ∈ M(F)`, so `g'⁻¹`, and therefore `g'`, lies in
  `levi χs`.
* `lowerInducedRepresentation_isAdmissible`: `normalizedInduction_isAdmissible`
  applied to the twist of the admissible `lowerRepresentation`.
* `lowerInducedRepresentation_isIrreducible`:
  `normalizedInduction_isIrreducible_of_unitary_regular` in `M'`, for the
  cocharacter `χs`, the representation `lowerRepresentation … π` (irreducible, and
  square integrable modulo `lowerCentral … CM` for `lowerMeasure … mu` by
  `lowerRepresentation_isSquareIntegrable`), the actual split center
  `lowerCentral_isActualSplitCenter`, the unitary character
  `lowerUnramifiedCharacterConjugation … z`, and the regularity just proved.

## Inequivalence

* `lowerTwistedRepresentation_isSquareIntegrable` and
  `lowerTwistedRepresentation_isIrreducible`: the twisted representation `τ_n` is
  square integrable modulo `lowerCentral … CM`
  (`isSquareIntegrableModCentralSubgroup_unitaryTwist`) and irreducible.
* `exists_lowerConjugator`: if the lower induced representations of `n₁` and `n₂`
  are equivalent, `exists_conjugation_of_normalizedInduction_embedding` in `M'`,
  applied to `τ_{n₁}`, `τ_{n₂}`, the irreducibility of the first induced
  representation and the given equivalence, yields `g`, the equivalence of
  membership and `E` as in the hypotheses of the key lemma. The ambient group is
  passed as `lowerAmbient i ν (rootSet i ν I')`, the spelling used by the lower
  definitions.
* `weyl_mem_lowerWeylSubgroup_of_conjugator`: if `h = n₂⁻¹ j(g) n₁ ∈ M(F)` for some
  `g ∈ M'(F)`, then `n₂ n₁⁻¹ = j(g · e₁(h⁻¹))` lies in `M'(F)`, so its class in the
  relative Weyl group lies in `lowerWeylSubgroup`
  (`mem_standardRelativeWeylGroup_iff`).
* `weyl_mem_lowerWeylSubgroup_of_lowerInduced_equiv` combines the last two items
  with the key lemma. This is part 2 of the statement.

## The theorem

`lowerInducedRegular` assembles the three parts. Part 1 is admissibility and
irreducibility. Part 2 is the preceding theorem. For part 3, an equivalence
between the representations of `R.normalizer s` and `R.normalizer t` gives, by
part 2 and `R.normalizer_spec`, that `(R.weyl t) (R.weyl s)⁻¹` lies in
`lowerWeylSubgroup`; by `weylIndexMk_eq_iff` and `R.weyl_spec` this is `s = t`.
