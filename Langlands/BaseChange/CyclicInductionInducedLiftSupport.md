# Supports of constant terms and trivially weighted orbital integrals

Module `Langlands.BaseChange.CyclicInductionInducedLiftSupport`.

- `charpoly_conj`: conjugation in `GL_n` does not change the characteristic polynomial.
- `kappaParabolicConstantTerm_eq_zero_of_charpoly`: let `Q` be a property of polynomials. If `φ`
  vanishes at every element of `GL_n(E)` whose characteristic polynomial fails `Q`, then its
  `κ`-weighted constant term `kappaParabolicConstantTerm` vanishes at every block diagonal element
  whose characteristic polynomial fails `Q`. The integrand at `(u, k)` evaluates `φ` at a
  conjugate of `x u`, and `x u` has the characteristic polynomial of `x`
  (`charpoly_leviEmbedding_mul_unipotent`).
- `isRegularSemisimple_of_kappaParabolicConstantTerm_ne_zero`: the constant term of a function
  supported in the regular semisimple set (`IsRegularSupported`) is supported in the block
  diagonal elements that are regular semisimple in `GL_n(E)`.
- `isRegularSemisimple_restriction_of_kappaParabolicConstantTerm_ne_zero`: for a cyclic
  extension `E/F` and a basis `b`, suppose a function on `GL_m(E)` is supported in the elements
  whose restriction of scalars is regular semisimple. Then its constant term is supported in the
  block diagonal elements with the same property. Regularity of the restriction depends only on
  the characteristic polynomial (`charpoly_restrictionMatrixAlgHom_congr`).
- `weightedOrbitalIntegral_eq_orbitalIntegral`: an orbital integral weighted by a character with
  only the value `1` is the ordinary orbital integral.
