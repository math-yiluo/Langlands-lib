# Spherical Hecke evaluation for a product of unramified induction factors

`UnramifiedInductionProductHeckeEvaluationStatement` fixes a prime `p` and
finite extensions `F` and `Eᵢ` of `ℚₚ` for a finite index set. It takes the
spherical Hecke algebras for `GL(n, F)` and `GL(nᵢ, Eᵢ)` with positive ranks
`n` and `nᵢ`, and coordinate homomorphisms from the upper algebras to a
nontrivial commutative complex algebra `C`. The positive integers `dᵢ` satisfy
`n = ∑ᵢ nᵢdᵢ`. Each lower test `f` admits a single element `g` of `C` such
that `χ(g) = ω(f)` for every compatible pair of characters. Compatibility
requires that `ω` be Satake for a lower label with Euler polynomial `P(X)` and
that the coordinate restrictions of `χ` be Satake for upper labels with Euler
polynomials `Pᵢ(X)` satisfying `P(X) = ∏ᵢ Pᵢ(X^dᵢ)`.

The polynomial substitution is the unramified induction of Euler labels used by
Henniart and Herb, *Automorphic Induction for GL(n) (over Local Non-Archimedean
Fields)*, §8.10, printed p. 177. The product accommodates the several factors
of the upper algebra that occur in the constant term in §7.8, printed pp. 170–171.
At an unramified place the `Eᵢ` are the upper completions above `F` and the `dᵢ`
are their residue degrees. The proof of Lemma 8.13, printed p. 179, gives the
induction of unramified parameters that yields this Euler product. The evaluation
statement follows by spherical Hecke generation by standard double cosets and
the inverse of the central double coset.

`unramifiedInductionProductHeckeEvaluation` divides each upper standard Hecke
element by its signed Satake normalization, sends it to `C`, and uses it as a
coefficient of a polynomial in `C[X]`. Applying a compatible character to the
coefficients recovers the upper Euler polynomial. After substituting `X^dᵢ`
into the `i`th polynomial and multiplying, the coefficient of degree `j`
multiplied by the lower signed normalization has the evaluation of the
lower `j`th standard element. The top coefficient is a unit since each upper
top coefficient is a scalar times the image of the central double coset. The
product calculation also gives degree `n`.

The proof evaluates both algebras in a function algebra indexed by the
compatible pairs of characters. The range of upper evaluation contains the
lower generator evaluations and the inverse of the image of the central
generator. The spherical generation theorem then puts every lower evaluation
in the upper range.
