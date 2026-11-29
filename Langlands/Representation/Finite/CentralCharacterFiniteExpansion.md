# Expansion at a finite level with prescribed central character

`HasFiniteCentralCharacterExpansion` records a finite expansion in traces of
irreducible finite-dimensional smooth representations with the prescribed scalar
character. The traces are bounded and locally constant.

The theorem `exists_centralCharacterFiniteExpansion` takes a homomorphism `i : A →* G` with
central image in the topological group `G`, a scalar character `ω : A →* ℂˣ`, and an open normal
subgroup `U` such that `i(A)U` has finite index in `G`. The input class function `f` satisfies
`f(i(z)g) = ω(z) f(g)` and is invariant under right multiplication by `U`. A locally constant
unitary character `χ : G →* ℂˣ` is trivial on `U` and makes `ω′ = ω * χ.comp i` have finite image.

The function `g ↦ χ(g) f(g)` descends to `G / (i(ker ω′)U)`. This quotient is finite because
`i(A)U` has finite index and `ω′` has finite image. The character expansion on the quotient
uses only terms with the prescribed twisted scalar character. Inflation and the inverse
twist give the original scalar character. Lifting the carrier through `ULift` allows the
output representation universe to be chosen independently of the group universe. Each
inflated trace has finite range, and the unitary inverse twist preserves its absolute value.

The expansion gives the finite-level character sum used by
`Langlands.JacquetLanglands.DivisionEllipticCompletenessReduction`. The role of character
completeness at fixed central character comes from Deligne–Kazhdan–Vignéras, 1984,
B.1.g–h, printed pp. 81–82 (PDF pp. 85–86, `bdkv-1984-representations-local-field`).
Badulescu, 2002, §6, printed pp. 745–746 (PDF pp. 51–52), describes the character basis for
the compact central quotient and the isometry of the matching elliptic pairings.
Section 5, “Surjectivité,” printed p. 741 (PDF p. 47), uses the pairing and character
completeness for the transfer (`badulescu-2002-jl-char-p`).
