# Elliptic character expansion of elliptically supported test functions, from the inverse Jacquet–Langlands transfer

The main theorem of this module is

```lean
theorem ellipticSupportedOrbitalCharacterExpansion_of_unitaryDivisionTransfer
    (hE : UnitaryDivisionTransferExistenceStatement.{u, uV, uW}) :
    EllipticSupportedOrbitalCharacterExpansionStatement.{u, uV}
```

It derives `Langlands.BaseChange.EllipticSupportedOrbitalCharacterExpansionStatement` from
`Langlands.JacquetLanglands.UnitaryDivisionTransferExistenceStatement`. The hypothesis is used
at an arbitrary universe `uW`, which is the universe of the carriers of the representations of
`Dˣ` in the intermediate expansion.

The target statement says that the `χ`-weighted orbital integral of a test function supported
in the regular elliptic set is a finite linear combination of conjugated characters of
irreducible square-integrable representations of `GL_n(F)` with central character `χ`. Its
Markdown page gives the sources, including Henniart–Lemaire (2011), II.4.9 and II.4.10, Lemme 1
(printed pp. 92–93), and Kazhdan (1986), Theorems C and D (printed p. 5).
The hypothesis says that every irreducible admissible representation of
`Dˣ` with a unitary scalar character has a Jacquet–Langlands partner on `GL_n(F)`, for a central
division algebra `D` of dimension `n ^ 2`. In the Library's formulation this is the
correspondence of Deligne–Kazhdan–Vignéras.

The Lean proof moves the problem to `Dˣ`, which is compact modulo its centre. There a locally
constant class function with a given scalar character is a finite combination of characters of
finite-dimensional representations, and the character relation of the Jacquet–Langlands
correspondence carries this expansion back to `GL_n(F)`.

## Auxiliary results

Public:

- `star_inv_eq_self_of_norm_eq_one`: `conj(w⁻¹) = w` for `|w| = 1`.
- `isCompact_support_schwartzBruhat`: a test function has compact support. Its support is
  closed because the function is locally constant, and it lies in the compact closed support.

Private (in the section `Lemmas`):

- `nontrivial_of_isIrreducible`: an irreducible representation has a nonzero carrier.
- `exists_scalarToCenter_eq`: every central element of `GL_n(F)` is a scalar matrix
  (`Matrix.GeneralLinearGroup.center_eq_range_scalar`).
- `exists_scalar_eq_center_unit`: every central unit of a central division algebra is a
  scalar.
- `exists_determinantNorm_scalar_ne_one`: for `0 < n`, the scalar matrix of a uniformizer has
  normalized absolute determinant different from `1`.
- `isSquareIntegrable_of_essential_of_unitary`: let `0 < n`, and let `ρ` be an essentially
  square-integrable representation of `GL_n(F)` on a nonzero space with a unitary central
  character. Then `ρ` is square-integrable. Essential square-integrability gives an exponent
  `s` such that the twist of `ρ` by `|det|^{-s}` is square-integrable with a unitary central
  character. `exponent_eq_of_unitaryCentralCharacter` compares the two unitary central
  characters at the scalar of the previous item and gives `s = 0`.

## Proof of the main theorem

Fix `F`, `0 < n`, a unitary character `χ` of the centre `Z` of `G = GL_n(F)`, Haar measures
`μZ` on `Z` and `μ` on `G / Z`, and a test function `h` supported in the regular elliptic set.
Let `Λ = centralOrbitalIntegral χ μZ μ h`. This is the left-hand side of the target identity.

1. *Invariance of `Λ`* (module `Langlands.BaseChange.CentralCharacterOrbitalIntegral`). The
   Haar measure `μ` is right-invariant (`GeneralLinear.haar_centralQuotient_isMulRightInvariant`,
   using that `G` is second countable and `Z` is closed). Hence `Λ` is invariant under
   conjugation. It satisfies `Λ(z γ) = χ(z)⁻¹ Λ(γ)` for `z ∈ Z`, and it is constant near every
   regular elliptic element.
2. *The zero case.* If `Λ` vanishes at every regular elliptic element, the empty family
   (`k = 0`) works.
3. *Smoothness of `χ`.* Otherwise choose a regular elliptic `γ₀` with `Λ(γ₀) ≠ 0`. Local
   constancy at `γ₀` and `Λ(z γ₀) = χ(z)⁻¹ Λ(γ₀)` give `χ(z) = 1` for `z` near `1`. So
   `ker χ` is open, and `ω = χ ∘ scalarToCenter` is a locally constant unitary character of `Fˣ`.
4. *Support.* Let `C` be the support of `h`. It is compact
   (`isCompact_support_schwartzBruhat`) and consists of regular elliptic elements. Suppose
   `Λ(γ) ≠ 0`. By `exists_ne_zero_of_centralOrbitalIntegral_ne_zero`, `z x γ x⁻¹ ∈ C` for some
   scalar `z = a` and some `x`. So `a γ` has the characteristic polynomial of an element of `C`
   (`Matrix.charpoly_units_conj`).
5. *The division algebra.* By `exists_centralDivisionAlgebra_finrank_eq_sq`, there is a central
   division algebra `D` with `finrank F D = n ^ 2`. Give it the module topology. Its reduced
   degree is `n`, and `Dˣ / Z(Dˣ)` is compact. Let `i : Fˣ →* Dˣ` be the scalar embedding.
6. *The transported function.* Let `f = conj ∘ divisionTransport Λ` on `Dˣ`. By steps 1 and 4
   and module `Langlands.JacquetLanglands.DivisionTransportedClassFunction`, `f` is locally
   constant and invariant under conjugation. It also satisfies `f(i(a) g) = ω(a) f(g)`, because
   `conj(ω(a)⁻¹) = ω(a)`.
7. *Finite expansion on `Dˣ`.* `exists_unitaryTwist_finite_range` gives a locally constant
   unitary character `χt` of `Dˣ` such that `ω · (χt ∘ i)` has finite image.
   `exists_isOpen_normal_rightInvariant` gives an open normal subgroup `U ⊆ ker χt` with
   `f(g u) = f(g)` for `u ∈ U`. The subgroup `i(Fˣ) U` is open and contains the centre, so it has
   finite index (`finiteIndex_of_open_of_center_le`). Then
   `exists_centralCharacterFiniteExpansion` gives finitely many finite-dimensional irreducible
   representations `B_j` of `Dˣ` with scalar character `ω` and coefficients `c_j` such that
   `f(g) = ∑_j c_j τ_j(g)` for all `g`, where `τ_j(g)` is the trace of `B_j(g)`.
8. *Jacquet–Langlands partners.* Each `B_j` is admissible, being finite-dimensional and smooth.
   The hypothesis `hE` gives a smooth representation `A_j` of `G` that forms a Jacquet–Langlands
   pair with `B_j`. In particular `A_j` is irreducible and essentially square-integrable. The
   trace `τ_j(g')` is a character value of `B_j` at every `g'` (`hasCharacterValue_trace`).
9. *Selection.* Let `J'` be the set of `j` such that `τ_j(g') ≠ 0` for some regular unit `g'`.
   For `j ∉ J'` the term `c_j τ_j` vanishes on the regular units, so it can be dropped.
10. *Central characters.* Let `j ∈ J'`. By Schur's lemma (`admissibleSchur_centralCharacter`),
    `A_j` has a central character `χ'`. Take a regular `g'` with `b = τ_j(g') ≠ 0` and a
    correspondent `γ` of `g'`. Then `a γ` corresponds to `i(a) g'`, and the two character values
    there are `χ'(a) (-1)^(n-1) b` and `ω(a) b`. The character relation of the pair
    (`IsJacquetLanglandsPair.character_eq`) gives `χ'(a) = ω(a)` after cancelling the nonzero
    factor `(-1)^(n-1) b`. So `A_j` has central character `χ`. By step 3 and
    `isSquareIntegrable_of_essential_of_unitary`, `A_j` is square-integrable.
11. *The identity.* Index `J'` by `Fin k` and take `ρ_k = A_{j_k}` and
    `a_k = (-1)^(n-1) conj(c_{j_k})`. Let `γ` be regular elliptic, and let `θ` be values of the
    characters of the `ρ_k` at `γ`. `regularEllipticCorrespondence` gives a regular `g'`
    corresponding to `γ`, so `Λ(γ) = conj(f(g')) = ∑_{j ∈ J'} conj(c_j) conj(τ_j(g'))`. The
    character relation gives `θ_k = (-1)^(n-1) τ_{j_k}(g')`, using uniqueness of character
    values (`HasCharacterValue.unique`). Since `((-1)^(n-1))² = 1`, each term equals
    `a_k conj(θ_k)`.

## Inputs

The reduction takes `hE` as its hypothesis. The proof uses the theorems
`regularEllipticCorrespondence`, `ellipticHeckeOrbitalLocalConstancy` (through
`CentralCharacterOrbitalIntegral`), `exists_centralCharacterFiniteExpansion`,
`exists_unitaryTwist_finite_range`, `admissibleSchur_centralCharacter` and
`exponent_eq_of_unitaryCentralCharacter`.
