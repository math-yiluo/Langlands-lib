# Proof of the rational cocharacter of the connected fixed group with no negative centralizer

The module `Langlands.Endoscopy.Weighted.FixedNegativeCentralizerCocharacterProof` proves
`FixedNegativeCentralizerCocharacterStatement` (module
`Langlands.Endoscopy.Weighted.FixedNegativeCentralizerCocharacter`) by the theorem
`Langlands.Endoscopy.Weighted.GradedNilpotent.fixedNegativeCentralizerCocharacter`.

## Statement

Let `k` be a finite field, `G` a connected reductive group over `k` with
`WaldspurgerGood N (ringChar k)` and absolute rank at most `N`, `a` an action of `μ_m` on `G`
with `(m : k) ≠ 0`, and `j : C ⟶ G` a smooth closed subgroup representing the fixed points of
`a`, with identity component `G₀` and inclusion `ι : G₀ ⟶ G`. If `X ∈ grade a r` lies in
`cocharacterPositiveLie ν` for some cocharacter `ν` of `G` over `k`, then there is a cocharacter
`χ : 𝔾_m ⟶ G₀` over `k` such that `X` has weight `2` for `χ ≫ ι` and, for every `i < 0`, no
nonzero vector of weight `i` for `χ ≫ ι` brackets `X` to zero. The statement and its
mathematical origin are described in `FixedNegativeCentralizerCocharacter.md`.

## Proof

The proof is the term

```
adjointExpansionReduction adjointUnipotentExpansionStatement associatedCocharacterData
  ambientBracketSurjectivity
```

and combines four theorems of the Library.

1. `adjointExpansionReduction : AdjointExpansionReductionStatement` (module
   `Langlands.Endoscopy.Weighted.AdjointExpansionReductionProof`). Its statement,
   `AdjointExpansionReductionStatement` (module `Langlands.Endoscopy.Weighted.AdjointExpansionReduction`),
   is the implication from `AdjointUnipotentExpansionStatement` to
   `FixedNegativeCentralizerCocharacterReductionStatement`. The latter (module
   `Langlands.Endoscopy.Weighted.FixedNegativeCentralizerCocharacterReduction`) is the implication
   `AssociatedCocharacterDataStatement → AmbientBracketSurjectivityStatement →
   FixedNegativeCentralizerCocharacterStatement`. Its proof carries out the descent: an
   associated cocharacter over a separable closure is replaced by one commuting with `μ_m`, then
   by one defined over `k` with values in `G₀`, and finally conjugated by a unipotent element so
   that `X` itself has weight `2`.
2. `adjointUnipotentExpansionStatement : AdjointUnipotentExpansionStatement` (module
   `Langlands.Endoscopy.Weighted.AdjointUnipotentExpansionProof`), the first-order expansion of
   the adjoint action of the rational points of the unipotent group `U(χ)` of a cocharacter `χ`.
3. `associatedCocharacterData : AssociatedCocharacterDataStatement` (module
   `Langlands.Endoscopy.Weighted.AssociatedCocharacterDataProof`), an associated cocharacter of a
   nilpotent element over a separable closure with the weight, centralizer and conjugacy
   properties of `IsAssociatedCocharacterData`.
4. `ambientBracketSurjectivity : AmbientBracketSurjectivityStatement` (module
   `Langlands.Endoscopy.Weighted.AmbientBracketDuality`): when `X` has weight `2` and no negative
   centralizer, `ad X` maps weight `i` onto weight `i + 2` for `i ≥ 1`.

Applying the first theorem to the second gives `FixedNegativeCentralizerCocharacterReductionStatement`,
and applying that to the third and fourth gives the statement.

## Checks

The module compiles with no errors or warnings, and the theorem depends only on the axioms
`propext`, `Classical.choice` and `Quot.sound`.
