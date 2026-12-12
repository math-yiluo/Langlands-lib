# Proof of `ComplexRegularUnitaryStatement`

Module: `Langlands.Representation.RealReductive.ComplexRegularUnitaryProof`.

`complexRegularUnitary n : ComplexRegularUnitaryStatement n` holds for every `n`. Let `κ` be
strictly decreasing, `λ = -w₀κ + ρ` and `wt = (-w₀κ, κ)`.

## Proof

The proof is `complexRegularUnitary_of_model` (module `ComplexRegularUnitaryExistence`)
applied to the Library theorem `complexUnitaryPrincipalSeriesModel`. That theorem gives a
unitary Hilbert model of every unitary minimal principal series.

1. **Existence.** The principal series unitarily induced from the characters
   `regularCharacter κ` (exponent `0`, weight `2λ_i`) has a unitary irreducible Hilbert model
   (`complexUnitaryPrincipalSeriesModel`). Its central characters are those of `wt`
   (`hasInfinitesimalCharacterOfWeight_of_model`).
2. **Uniqueness.** `regularUnitary_unique` (module `ComplexRegularUnitaryUniqueness`). The
   `U(n)`-finite vectors of every such representation form the principal series of
   `regularCharacter κ` up to the order of the characters
   (`complexRegularUnitaryPrincipalSeries`). The proof of that theorem uses the Langlands
   classification of `GL_n(ℂ)`, the lowest `U(n)`-type of a standard module and the Dirac
   inequality of Parthasarathy. Two unitary representations with isomorphic `U(n)`-finite
   modules are unitarily equivalent (`exists_unitary_equiv_of_gk`).
3. **Stability under `θ`.** `regularUnitary_twist`: `P ∘ θ` is again a unitary irreducible
   representation with the infinitesimal character of `wt`, so part (2) applies.

The classification of the unitary dual of `GL_n(ℂ)` is neither stated nor used.

## Sources

* Langlands classification for `GL_n(ℂ)`: A. W. Knapp, *Local Langlands correspondence: the
  archimedean case*, Proc. Sympos. Pure Math. 55, Part 2 (1994), (4.1)–(4.5) and Theorems 4–5,
  printed pp. 405–406.
* Lowest `K`-types: D. A. Vogan, Jr., *The unitary dual of GL(n) over an archimedean field*,
  Invent. Math. 83 (1986), Theorem 4.9, printed p. 459, and Theorem 6.4, printed p. 464.
* The Dirac inequality: R. Parthasarathy, *Dirac operator and the discrete series*, Ann. of
  Math. 96 (1972), in the form of Borel–Wallach (2000), II.6.11–6.12, printed pp. 46–47.
* The statement: A. I. Badulescu and D. Renard (2010), Theorem 7.2 and Proposition 9.1,
  printed pp. 1130 and 1132; L. Clozel (1991), §3.2, (3.3)–(3.5), printed p. 109. Their proofs
  use the classification of the unitary dual; the proof here does not.
