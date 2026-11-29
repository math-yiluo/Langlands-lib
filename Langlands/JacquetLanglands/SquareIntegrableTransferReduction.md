# Existence of the Jacquet–Langlands transfer of a square-integrable representation, from its inputs

`SquareIntegrableTransferReductionStatement` says that three statements imply
`SquareIntegrableTransferExistenceStatement.{u, uV, uW}`.
The theorem `squareIntegrableTransferExistence_of_inputs` proves this implication.

- `UnitaryDivisionTransferExistenceStatement.{u, uV, uW}` (every irreducible admissible
  representation of `Dˣ` with unitary central character has a Jacquet–Langlands partner on
  `GL_n(F)`),
- `DivisionEllipticOrthogonalityStatement.{u, uV}` (Clozel's elliptic orthogonality relations,
  read on `Dˣ / Z(Dˣ)`),
- `DivisionEllipticCompletenessStatement.{u, uV, uW}` (completeness of the characters of `Dˣ`
  against the transferred character of a square-integrable representation).

The argument follows the surjectivity step in Deligne–Kazhdan–Vignéras, 1984,
B.1.g–h, printed pp. 81–82 (PDF pp. 85–86, `bdkv-1984-representations-local-field`).
Badulescu, 2002, §6, printed pp. 745–746 (PDF pp. 51–52), gives the character basis
for the group compact modulo its centre and the isometry of the matching elliptic
pairings. Section 5, “Surjectivité,” printed p. 741 (PDF p. 47), applies that isometry
and character completeness to show surjectivity onto the inner form
(`badulescu-2002-jl-char-p`).

## The proof

Let `F` be a nonarchimedean local field of characteristic zero and `D` a finite-dimensional
central division algebra over `F` with its module topology. Let `A` be an irreducible
square-integrable smooth representation of `GL_n(F)` and suppose `Module.finrank F D = n ^ 2`.
The degree equation for the reduced norm gives
`reducedDegree F D = n`. Consequently `n ≥ 1`, and `exists_corresponds` supplies a split
correspondent for every regular division unit.

1. Restrict the unitary central character supplied by `IsSquareIntegrable` to scalar matrices
   to obtain the scalar character `ω` of `A`.
2. `BaseChange.ordinaryRegularSemisimpleCharacterValues_charZero` supplies local character
   values `ΘA` at the regular elliptic elements.
3. `DivisionEllipticCompletenessStatement`, for the Haar measure `ν = Measure.haar` on
   `Dˣ ⧸ Z(Dˣ)`, gives an irreducible admissible `B` of `Dˣ` with scalar character `ω`, local
   values `ΘB`, and a quotient function `p` with `∫ p dν ≠ 0`. On a matching pair `(g, g')`
   the value is `p (g' Z) = ΘA g · conj (ΘB g')`. Since `p` vanishes on nonregular cosets, a
   point where `p` is nonzero gives a matching pair with `ΘB g' ≠ 0`.
4. `UnitaryDivisionTransferExistenceStatement` gives a split partner `A'` of `B`.
   Schur's lemma gives a central character for `A'`. Translate the chosen matching pair by
   each common scalar using `Corresponds.scalar_mul`. The local values scale by the two
   scalar characters (`hasCharacterValue_mul_left_of_scalar`). Their signed equality and
   the nonzero value at `g'` give equality of the characters on scalars. Because every
   central element of `GL_n(F)` is scalar, the unitary central character of `A` also acts on
   `A'`.
5. The pair relation makes `A'` essentially square-integrable. Its unitary central character
   makes it square-integrable. In `isSquareIntegrable_of_essential_of_unitary`, the real twist
   exponent vanishes by `exponent_eq_of_unitaryCentralCharacter`, applied at a scalar matrix
   with `|det| ≠ 1`.
6. `DivisionEllipticOrthogonalityStatement` for `(A, A')` gives a function `p₂` with
   `p₂ (g' Z) = ΘA g · conj (ΘA' g)` and `∫ p₂ dν = (ν univ).toReal` if `A ≅ A'`, `0`
   otherwise. On every matching pair, the pair relation gives
   `ΘA' g = (-1)^(n-1) ΘB g'`. Both quotient functions vanish on nonregular cosets, so
   `p₂ = (-1)^(n-1) p` everywhere. The integral of `p₂` is nonzero, giving `A ≅ A'`.
7. `IsJacquetLanglandsPair.of_equiv` transports the pair `(A', B)` to `(A, B)`.

`squareIntegrableTransferExistence_of_splitCoefficients` uses the normalized
matching Weyl formula to derive division orthogonality from the split
orbital-coefficient and trace-coefficient formulas. It obtains completeness
from the diagonal pairing and the finite character expansion on the compact
central quotient, then applies the forward reduction with those inputs.
