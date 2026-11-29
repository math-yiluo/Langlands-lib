# The elliptic coefficient norm from orthogonality on the division central quotient

Lean module: `Langlands.JacquetLanglands.TransferInputs.EllipticNormReduction`.

## Contents

- `compactSpace_divisionCentralQuotient`: for a finite-dimensional division algebra `D` over a
  nonarchimedean local field `F`, with its module topology, the quotient `Dˣ ⧸ Z(Dˣ)` is
  compact.
- `EllipticNormReductionStatement.{u, uV, uW}`: the implication

  `DivisionEllipticOrthogonalityStatement.{u, uV} → EllipticNormTransferStatement.{u, uV, uW}`.

  The field `F` and the algebra `D` live in `Type u`, the carrier of the split representation
  `π` of `GL_n(F)` in `Type uV` (the carrier universe of both representations in the premise),
  and the carriers of the representations `τ j` of `Dˣ` in `Type uW`.
- `ellipticNormTransfer_of_divisionEllipticOrthogonality`: the implication as a theorem, with
  the premise as an explicit hypothesis.
- `ellipticNormReduction`: the proof of `EllipticNormReductionStatement`, with no further
  hypothesis.

The premise `DivisionEllipticOrthogonalityStatement` is the elliptic orthogonality relation of
square-integrable characters of `GL_n(F)` (Clozel 1991, Theorem 3) read on `Dˣ ⧸ Z(Dˣ)`
through the correspondence of regular elliptic elements: for irreducible square-integrable
`ρ`, `π` with equal unitary central characters, the function equal to `Θ_ρ(g) conj Θ_π(g)` at
the coset of a unit `g'` corresponding to `g`, and to `0` at the nonregular cosets, is
integrable for every Borel Haar measure `ν`, with integral `ν(univ)` if `ρ ≅ π` and `0`
otherwise. The conclusion `EllipticNormTransferStatement` says that if the character of an
irreducible square-integrable `π` agrees at corresponding regular elements with
`∑ j, a j * Θ_{τ j}` for pairwise inequivalent irreducible admissible representations `τ j` of
`Dˣ`, then `∑ j, ‖a j‖ ^ 2 = 1`.

This is the argument of Deligne–Kazhdan–Vignéras, §B.1.f: the orthogonality relations of
characters on `GL_n(F)` (their §A.3), transported to `Dˣ`, together with those of the
characters of `Dˣ`, compact modulo its centre, force the expansion of a square-integrable
character to have coefficients of total squared norm one.

## Supporting modules

The proof uses these results, each proved in the named module:

- `Langlands.JacquetLanglands.TransferInputs.EllipticNormCentralCharacter`:
  `scalarCharacter_eq_of_ne_zero_coefficient` (every summand with nonzero coefficient has, on the
  scalar units `Fˣ`, the central character of `π`) and `divisionScalarToCenter_surjective` (the
  scalar units exhaust the centre of `Dˣ`).
- `Langlands.JacquetLanglands.TransferInputs.CompactCentralCharacterPairing`:
  `exists_compactCentralCharacterPairing`, the orthogonality relation for two smooth
  finite-dimensional representations of a group compact modulo its centre with the same unitary
  central character: `star χ_ρ · χ_σ` descends to the central quotient, is integrable for a
  left-invariant probability measure, and has integral `dim Hom_G(ρ, σ)`.
- `Langlands.JacquetLanglands.TransferInputs.DivisionRegularConull`:
  `divisionRegularQuotientOpenConull`, an open set of `Dˣ ⧸ Z(Dˣ)` whose points are the cosets of
  the regular units and whose complement is null for every Borel Haar measure.
- `Langlands.JacquetLanglands.DivisionTraceIndependence`: `exists_corresponds_of_finrank`
  (every regular unit of `D`, `dim_F D = n ^ 2`, corresponds to some element of `GL_n(F)`).

It uses `compactSpace_divisionCentralQuotient` from `Langlands.JacquetLanglands.DivisionDeterminantWindow` and `irreducibleDivisionUnitsFiniteDimensional` (module
`Langlands.JacquetLanglands.CorrespondenceInputs.DivisionUnitsFiniteDimensionalProof`),
`admissibleSchur_centralCharacter` (module `Langlands.Representation.Smooth.Schur.Proof`),
`BaseChange.ordinaryRegularSemisimpleCharacterValues_charZero` (module
`Langlands.BaseChange.TwistedCharacterRegularValues`), `hasCharacterValue_trace` and
`exists_isHaarMeasure_centralQuotient`.

## Compactness of the central quotient

The left quotient of the division unit group by its centre is compact. The ordinary quotient map is constant on each central coset and descends to a continuous surjection from that compact space to `Dˣ ⧸ Z(Dˣ)`. Its image is compact.

## The proof of the reduction

Fix `F`, `D`, `n`, `π`, `J`, `τ` and `a` as in `EllipticNormTransferStatement`, together with
the expansion hypothesis.

1. **Division characters are traces.** Each `τ j` is finite-dimensional
   (`irreducibleDivisionUnitsFiniteDimensional`), so its character value at every unit is the
   trace `(τ j).character g'` (`hasCharacterValue_trace`). The expansion hypothesis becomes:
   `π` has character value `∑ j, a j * (τ j).character g'` at every `g` corresponding to `g'`.
2. **Central characters.** `π` has a unitary central character `cπ` (square-integrability, for
   a Haar measure on `GL_n(F)` modulo its centre from `exists_isHaarMeasure_centralQuotient`), and
   each `τ j` has a central character `ω j` (`admissibleSchur_centralCharacter`). Restrict to the
   index set `I = {j | a j ≠ 0}` and write `b i = a i`. By
   `scalarCharacter_eq_of_ne_zero_coefficient`, for `i ∈ I` the character `ω i` agrees on the
   scalar units with the central character of `π`; as the scalars exhaust the centre of `Dˣ`,
   every `ω i` is unitary and all of them are equal.
3. **Haar probability.** `Dˣ ⧸ Z(Dˣ)` is compact (`compactSpace_divisionCentralQuotient`); let
   `ν` be the Haar measure on its Borel σ-algebra normalized by `ν(univ) = 1`.
4. **Orthogonality on the split side.** Choose character values `Θ` of `π` at the regular
   elliptic elements (`BaseChange.ordinaryRegularSemisimpleCharacterValues_charZero`). The
   premise, applied with `ρ = π`, `cρ = cπ`, gives an integrable `p` on `Dˣ ⧸ Z(Dˣ)` with
   `p(g'Z) = Θ(g) conj Θ(g)` for `g` corresponding to `g'`, and `∫ p dν = ν(univ) = 1`.
5. **Orthogonality on the division side.** For `i, j ∈ I`,
   `exists_compactCentralCharacterPairing` (equal unitary central characters by step 2) gives an
   integrable `P i j` with `P i j (g'Z) = conj χ_{τ i}(g') χ_{τ j}(g')` and
   `∫ P i j dν = dim Hom(τ i, τ j)`.
6. **Comparison almost everywhere.** On the open conull set of regular cosets
   (`divisionRegularQuotientOpenConull`) each `g'` corresponds to some `g`
   (`exists_corresponds_of_finrank`), and `Θ(g) = ∑_{i ∈ I} b i χ_{τ i}(g')` by uniqueness of
   character values. Expanding the product gives, `ν`-almost everywhere,
   `p = ∑_{i, j ∈ I} conj (b i) b j P i j`.
7. **Schur's lemma.** Integrating, `1 = ∫ p dν = ∑_{i, j} conj (b i) b j dim Hom(τ i, τ j)`. The
   intertwining space is one-dimensional for `i = j`
   (`Representation.IsIrreducible.finrank_intertwiningMap_self`) and zero for `i ≠ j`, because
   the `τ j` are pairwise inequivalent. Hence `∑_{i ∈ I} ‖b i‖ ^ 2 = 1`.
8. **Conclusion.** The indices outside `I` have `a j = 0`, so
   `∑ j, ‖a j‖ ^ 2 = ∑_{i ∈ I} ‖b i‖ ^ 2 = 1`.

The proof uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Source

P. Deligne, D. Kazhdan and M.-F. Vignéras, *Représentations des algèbres centrales simples
p-adiques*, in J. N. Bernstein, P. Deligne, D. Kazhdan and M.-F. Vignéras, *Représentations
des groupes réductifs sur un corps local*, Travaux en cours, Hermann, Paris (1984), pp. 33–117:
§B.1.f (printed p. 81, PDF p. 85) for the argument, and §A.3, *Formules d'orthogonalité des
caractères* (printed pp. 50–60, PDF pp. 54–64), for the orthogonality relations. Literature ID
`bdkv-1984-representations-local-field`, SHA-256
`c1a4b4bd79575b5b41c15e1dacaf9a8094bd05c189efed06e27c62a64d22fcc3`.
