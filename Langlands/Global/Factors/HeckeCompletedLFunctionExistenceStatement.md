# Existence of the completed L-function of a Hecke character

The module `Langlands.Global.Factors.HeckeCompletedLFunctionExistenceStatement` states the
proposition `Langlands.Global.HeckeCompletedLFunctionExistenceStatement`: every Hecke character
of a number field has a completed L-function. The module states the proposition and does not
prove it.

## The statement

For every number field `K` and every Hecke character `χ : HeckeCharacter K` there is a function
`Λ : ℂ → ℂ` with `χ.IsCompletedLFunction Λ`. The predicate `HeckeCharacter.IsCompletedLFunction`
of `Langlands.Global.Factors.HeckeCompletedLFunction` says that `Λ` is the completed L-function
\(s \mapsto L(\chi\|\cdot\|^s) = \prod_v L_v(\chi_v\|\cdot\|_v^s)\), archimedean factors
included:

- `Λ` is meromorphic on all of `ℂ`;
- for presentations of the archimedean components of `χ` and some real \(\sigma_0\), for
  \(\operatorname{Re} s > \sigma_0\) the product over the finite places of the local factors
  `LocalFactor.PadicAbelian.lFactor` of `χ` at `s` converges to `Λ s` times the product of the
  denominators of the archimedean local factors of `χ` at `s`.

The page of `Langlands.Global.Factors.HeckeCompletedLFunction` describes the normalizations and
the uniqueness of `Λ` away from a discrete set.

## Source

The meromorphic continuation of the L-functions of Hecke characters is due to E. Hecke
(*Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung der Primzahlen*,
Math. Z. 1 (1918), 357–376, and Math. Z. 6 (1920), 11–51). The adelic proof is
J. Tate's thesis (*Fourier analysis in number fields and Hecke's zeta-functions*, 1950,
published in J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic Number Theory*, 1967),
Main Theorem 4.4.1 (p. 339) with §4.5 (pp. 341 ff.), and, in the normalization of the Library,
J. Tate, *Number theoretic background* (Proc. Sympos. Pure Math. 33, part 2, 1979), the theorem
of (3.5.3) (p. 16): the product of the local factors over all places converges in a right
half-plane and extends to a meromorphic function, which for a quasicharacter is Hecke's result.

The Library's `HeckeGlobalFunctionalEquationStatement`
(`Langlands.Global.Factors.HeckeFunctionalEquationStatement`), proved as
`heckeGlobalFunctionalEquation_proof`, asserts for a Hecke character, among other things, the
convergence of the Euler product in a right half-plane and the meromorphic continuation of the
completed L-function. This module does not derive the present proposition from it.
