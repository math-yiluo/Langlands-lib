# Proof of the completeness of division characters against square-integrable characters

The module `Langlands.JacquetLanglands.DivisionEllipticCompletenessProof` proves the theorem
`Langlands.JacquetLanglands.divisionEllipticCompleteness.{u, uV, uW}`, whose type is exactly
the proposition `Langlands.JacquetLanglands.DivisionEllipticCompletenessStatement.{u, uV, uW}`
of `Langlands/JacquetLanglands/DivisionEllipticCompletenessStatement.lean`, with all three
universe parameters free.

Let `D` be a central division algebra of dimension `n^2` over a nonarchimedean local
field `F` of characteristic zero, and `ν` a Haar measure on `Dˣ ⧸ Z(Dˣ)`. For every irreducible
square-integrable representation `ρ` of `GL_n(F)` with scalar character `ω` and character values
`Θρ` on the regular elliptic elements, there is an irreducible admissible smooth representation
`B` of `Dˣ` with the same scalar character `ω` and character `ΘB` such that the function on
`Dˣ ⧸ Z(Dˣ)` equal to `Θρ g · conj (ΘB g')` when `g ↔ g'` and to `0` off the regular units is
`ν`-integrable with nonzero integral. This is the completeness step of Deligne–Kazhdan–Vignéras
1984, B.1.g, printed pp. 81–82 (`bdkv-1984-representations-local-field`), applied to the
character transported from `ρ`.

## Route

```lean
divisionEllipticCompleteness_of_orthogonality divisionEllipticOrthogonality.{u, uV}
```

1. `Langlands.JacquetLanglands.divisionEllipticCompleteness_of_orthogonality`
   (module `Langlands.JacquetLanglands.DivisionEllipticCompletenessReduction`) proves
   `DivisionEllipticOrthogonalityStatement.{u, uV} → DivisionEllipticCompletenessStatement.{u, uV, uW}`
   for all universes. Diagonal orthogonality gives a positive integral of the squared norm
   of the transported character, which therefore has a nonzero value at some regular unit.
   Local constancy and compactness of `Dˣ ⧸ Z(Dˣ)` give a neighborhood for which a truncation
   of the character has a finite expansion in traces of irreducible representations of `Dˣ`
   with scalar character `ω`. The resulting nonzero pairing with the truncation gives a
   nonzero pairing with at least one of those traces.
2. `Langlands.JacquetLanglands.divisionEllipticOrthogonality`
   (module `Langlands.JacquetLanglands.DivisionEllipticOrthogonalityProof`) proves
   `Langlands.JacquetLanglands.DivisionEllipticOrthogonalityStatement.{u, uV}`, the orthogonality
   of transported square-integrable characters on `Dˣ ⧸ Z(Dˣ)` (Clozel 1991, Theorem 3, carried
   to `Dˣ` as in Badulescu 2002, §6).

## Axioms

The proof uses only `propext`, `Classical.choice` and `Quot.sound`.
