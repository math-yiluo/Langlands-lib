# A constituent of multiplicity one under a character-twisted operator

The module `Langlands.BaseChange.TwistedCharacter.CharacterTwistMultiplicityOne` shows that a
constituent of composition multiplicity one splits off the twisted trace of a finite-length
representation with coefficient one.

Throughout, `χ : G → ℂ` has nonzero values and an endomorphism `T` of a representation `ρ` is
`χ`-twisted when `ρ(g) ∘ T = χ(g) · (T ∘ ρ(g))` for all `g` (as in the module
`Langlands.BaseChange.TwistedCharacter.CharacterTwistDevissage`).

## Main results

`exists_characterTwistStable_constituent`. Let `X` be a smooth representation of finite length,
`T` a bijective `χ`-twisted endomorphism of `X`, and `ρ₀` an irreducible smooth representation
with a nonzero `χ`-twisted endomorphism `A₀` and with `compositionMultiplicity ⟨X, _⟩ ρ₀ = 1`.
Then there are an invariant subspace `Y` of `X` with `T(Y) ⊆ Y` and a surjective intertwiner
`q : Y → ρ₀` whose kernel `Z` satisfies `T(Z) ⊆ Z`, such that `ρ₀` has multiplicity `0` in
`X / Y` and in `Z`, and the operator induced by `T` on `Y / Z` is nonzero.

`twistedDistribution_sub_mem_of_multiplicityOne`. If moreover `G` is a locally compact,
Hausdorff, totally disconnected topological group with Borel σ-algebra and `X` is admissible,
there are an admissible `D` with `D ≅ ρ₀` (namely `Y / Z`) and a nonzero `χ`-twisted endomorphism
`A` of `D` (induced by `T`) such that, for every left-invariant measure `μ` finite on compact
sets and every subspace `L` of distributions containing the twisted distributions of all
`χ`-twisted endomorphisms of the admissible irreducible smooth subquotients of `X` not isomorphic
to `ρ₀`,

```text
tr(X(φ) ∘ T) − tr(D(φ) ∘ A)   (as distributions in φ)   lies in L.
```

## Auxiliary results

- `OccursBetween σ P S`, for invariant subspaces `P`, `S` of `ρ`: some invariant `U ≤ S` maps
  onto `σ` by an intertwiner vanishing on `U ∩ P`. `OccursBetween.mono` is monotonicity;
  `OccursBetween.split` (for irreducible `σ`): an occurrence between `P` and `S` lies between
  `P` and `S ∩ M` or between `M` and `S`, since the intertwiner restricted to `U ∩ M` is onto
  or zero.
- `OccursBetween.of_twisted_surjective`: if `f` is a surjective `ψ`-twisted endomorphism of `ρ`
  and `B` a surjective endomorphism of `σ` with `B(σ(g) y) = ψ(g) σ(g)(B y)`, an occurrence of
  `σ` between `0` and `S` gives one between `0` and any `S'` containing `f⁻¹(S)`: compose with
  `f` and `B`.
- `OccursBetween.isSubquotient_toRepresentation`, `OccursBetween.isSubquotient_quotient` and
  `occursBetween_bot_top_of_isSubquotient` relate occurrences to subquotients of `S` and of
  `ρ / P`; `exists_intertwiningMap_factor` factors an intertwiner through a surjective one whose
  kernel it kills.
- `bijective_of_character_twisted`: a nonzero `χ`-twisted endomorphism of an irreducible
  representation is bijective (its kernel and image are invariant);
  `character_twisted_symm`: the inverse of a bijective `ψ`-twisted endomorphism is
  `ψ⁻¹`-twisted.
- `smoothSubrepresentation_hasFiniteLength`, `smoothQuotient_hasFiniteLength` and
  `compositionMultiplicity_eq_subrepresentation_add_quotient` (from
  `compositionFactors_shortExact`): multiplicities add along `0 → S → A → A / S → 0`.
- `subrepresentation_isSubquotient`, `quotient_isSubquotient` and `smoothIsSubquotient_trans`
  for smooth subquotients.

## Proof of `exists_characterTwistStable_constituent`

Write `Occ(M)` for "`ρ₀` occurs between `0` and `M`".

1. *Multiplicity one.* If `Occ(M)` and `ρ₀` occurs between `M` and `X`, then `ρ₀` is a
   subquotient of both `M` and `X / M`, so its multiplicity in `X` is at least two. With
   `OccursBetween.split` this makes `{M | Occ(M)}` closed under intersection. `X` is Artinian,
   so this set has a minimal element, which is then the least element; from it one obtains `Y`
   with `q : Y ↠ ρ₀` such that `Occ(M)` implies `Y ≤ M`.
2. *`T(Y) = Y`.* By `OccursBetween.of_twisted_surjective` applied to `T` and `A₀⁻¹`, `ρ₀`
   occurs between `0` and the preimage `T⁻¹(Y)`, so `Y ≤ T⁻¹(Y)`. Applied to `T⁻¹` and `A₀`,
   it occurs between `0` and `T(Y)`, so `Y ≤ T(Y)`. Thus `T` restricts to a surjective
   `χ`-twisted endomorphism `T_Y` of `Y`.
3. *Multiplicities.* `ρ₀` occurs in `Y`, so it has multiplicity `0` in `X / Y`. It occurs in
   `Y / Z ≅ ρ₀`, so it has multiplicity `0` in `Z = ker q`. Hence every intertwiner `Y → ρ₀`
   vanishes on `Z` (its restriction to `Z` is onto or zero).
4. *`T(Z) ⊆ Z`.* `A₀⁻¹ ∘ q ∘ T_Y` is an intertwiner `Y → ρ₀`, so it vanishes on `Z`.
5. *Nonzero quotient operator.* For `y ≠ 0` in `ρ₀`, write `y = q(T_Y w')`; then the class of
   `w'` in `Y / Z` is not sent to `0`.

## Proof of `twistedDistribution_sub_mem_of_multiplicityOne`

Take `Y`, `q`, `Z` from `exists_characterTwistStable_constituent`. The pieces `Y`, `X / Y`, `Z`
and `D = Y / Z` are admissible (`isAdmissible_iff_of_shortExact`), and `D ≅ ρ₀` through `q`.
Additivity of twisted distributions (`twistedDistribution_shortExact`) along
`0 → Y → X → X / Y → 0` and `0 → Z → Y → D → 0` gives

```text
tr(X(φ) ∘ T) = tr(Z(φ) ∘ T_Z) + tr(D(φ) ∘ A) + tr((X / Y)(φ) ∘ T_{X/Y}).
```

`Z` and `X / Y` have finite length and no constituent isomorphic to `ρ₀`; their irreducible
subquotients are subquotients of `X`. So `twistedDistribution_mem_of_finiteLength_character`
puts their two terms in `L`.

## Sources

Zelevinsky's multiplicity-one result (A. V. Zelevinsky, *Induced representations of reductive
p-adic groups II*, Ann. Sci. ENS (4) 13 (1980), Proposition 8.4) gives a nonzero coefficient in
the twisted trace of an induced representation: in step 4 of the argument in the Markdown of
`InducedKappaTwistedTraceDecompositionStatement`, the coefficient is the entry of the invertible
`1 × 1` multiplicity matrix of the socle layer containing the constituent. This module reaches
the same conclusion by another mechanism: the `T`-stable subquotient `Y / Z ≅ ρ₀` constructed
above splits off with coefficient one. The lattice argument with `OccursBetween` and
the twisted transport of occurrences are derived here; additivity of twisted traces along exact
sequences is that of G. Henniart and B. Lemaire, *Changement de base et induction automorphe
pour GL_n en caractéristique non nulle*, Mém. SMF 124 (2011), II.5.2.
