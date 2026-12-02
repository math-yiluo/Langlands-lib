# The Langlands quotient among the irreducible subquotients (Renard VII.4.2): proof

Module `Langlands.Representation.LanglandsClassification.LanglandsQuotientExponentCharacterizationProof`.
Namespace `Langlands.Aubert.General.RepresentedParabolic`. Universe parameters `u, v`.

The theorem

```lean
theorem langlandsQuotientExponentCharacterization :
    LanglandsQuotientExponentCharacterizationStatement.{u, v}
```

proves the published proposition
`Langlands.Aubert.General.RepresentedParabolic.LanglandsQuotientExponentCharacterizationStatement`
of [LanglandsQuotientExponentCharacterizationStatement](LanglandsQuotientExponentCharacterizationStatement.md)
at its two arbitrary universes `u` (the field) and `v` (the carrier of `σ`). The theorem has
no hypotheses, and its type is exactly the proposition. It uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French edition dated
9 July 2026, registered as `renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`: VII.4.2, the sentence
after the proof of (i) (printed p.243 / PDF p.249). For a Langlands triplet
`(P = MN, σ, ψ)` and the parabolic `P̄` opposite to `P`, an irreducible subquotient `π` of
`i_P^G(σ ⊗ ψ)` is its Langlands quotient if and only if
`ℜ(ψ) ∈ ℜ(Exp(A_M, r_{P̄}^G(π)))`. The statement's Markdown explains how this is
formalized ("the Langlands quotient" as "an irreducible quotient of `i_P^G(σ ⊗ ψ)`", the
opposite parabolic as any `P̄` with Levi `M` and `P(F) ∩ P̄(F) = M(F)`).

## What is proved

For every nonarchimedean local field `k : Type u`, every connected reductive `G` over
`Spec k` whose rational points are locally compact and a nonarchimedean group in the point
topology, every Langlands triplet `(P = MU, σ, ψ)` with split component `a : A → M`
(`IsLanglandsTriplet`), every parabolic `P̄ = M Ū` with `lbar ≫ pbar = l ≫ p` and
`pointImage p ⊓ pointImage pbar = pointImage (l ≫ p)`, and every irreducible smooth
representation `π` of `G(F)` on a carrier in `Type (max u v)` that is a subquotient of
`I = i_P^G(σ ⊗ ψ)`:

- `π` is an irreducible quotient of `I` (`Classification.IsIrreducibleQuotient`)
- if and only if some `χ ∈ normalizedJacquetExponents pbar lbar rbar … ha π` has
  `Plancherel.SplitTorus.normalizedRealPart … χ = leviUnramifiedRealPart l hl a ha ψ`.

## Proof

The proof is one application of two proved Library theorems.

1. `langlandsQuotientExponentCharacterizationFromSecondAdjointness`
   ([LanglandsQuotientExponentCharacterizationFromSecondAdjointnessProof](LanglandsQuotientExponentCharacterizationFromSecondAdjointnessProof.md))
   proves `LanglandsQuotientExponentCharacterizationFromSecondAdjointnessStatement.{u, v}`,
   the implication

   ```
   LeviSecondAdjointnessStatement.{u, v} →
     LanglandsQuotientExponentCharacterizationStatement.{u, v}
   ```

   Its proof follows Renard's argument. For (⇒), second adjointness turns a surjection
   `I → π` into a nonzero map `σ ⊗ ψ → r_{P̄}^G(π)`; since `σ` is irreducible and
   tempered, `A(F)` acts on `σ ⊗ ψ` by a character with normalized real part `ℜ(ψ)`, which
   is therefore an exponent of `r_{P̄}^G(π)`. For (⇐), the geometric lemma filters
   `r_{P̄}^G(I)`; on every piece other than the identity piece `σ ⊗ ψ`, no exponent has
   real part `ℜ(ψ)` (the `PP̄`-regularity of VII.4.1). An element of the group algebra of
   `A(F)` that kills the quotient of `r_{P̄}^G(I)` by the identity piece and acts nonzero on
   `r_{P̄}^G(π)` then gives a nonzero map `σ ⊗ ψ → r_{P̄}^G(π)`, and second adjointness
   turns it back into a surjection `I → π`.
2. `leviSecondAdjointness`
   ([LeviSecondAdjointnessProof](../Exponents/LeviSecondAdjointnessProof.md)) proves
   `LeviSecondAdjointnessStatement.{u, v}` (Renard VI.9.6, (VI.9.6.1)): for every pair of
   rational parabolics `P = MN`, `P̄ = M N̄` with the same Levi and
   `P(F) ∩ P̄(F) = M(F)`, normalized induction `i_P^G` is left adjoint to normalized
   Jacquet restriction `r_{P̄}^G` on smooth representations with carriers in
   `Type (max u v)`. It has no hypotheses.

The term is `langlandsQuotientExponentCharacterizationFromSecondAdjointness.{u, v}
leviSecondAdjointness.{u, v}`. Both theorems are used at the universes `u, v` of the target;
no universe is identified with another and no hypothesis is added.

## Imports

| Module | Used for |
| --- | --- |
| `Langlands.Representation.LanglandsClassification.LanglandsQuotientExponentCharacterizationFromSecondAdjointnessProof` | `langlandsQuotientExponentCharacterizationFromSecondAdjointness`, and through its imports the target statement `LanglandsQuotientExponentCharacterizationStatement` |
| `Langlands.Representation.Exponents.LeviSecondAdjointnessProof` | `leviSecondAdjointness` |
