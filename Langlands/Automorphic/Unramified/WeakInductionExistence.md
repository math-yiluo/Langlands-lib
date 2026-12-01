# Existence of the numerical weak induction of a Hecke character

Module `Langlands.Automorphic.Unramified.WeakInductionExistence`. Let `E'/E` be a finite
extension of number fields and `χ` a Hecke character of `E'`. The module constructs a spectral
system of rank `[E' : E]` on the finite places of `E` whose Euler polynomials are those of the
induction of `χ` (`SpectralSystem.IsWeakInductionOf`). No automorphic object is involved.

## The induced Euler polynomial

Namespace `Langlands.Automorphic.Unramified.WeakInduction`, for the induced Euler polynomial
`∏_{w | v} (1 - χ_w(ϖ_w) X ^ f(w|v))` (`inducedEulerPolynomial`):

- `eval_zero_inducedEulerPolynomial`: its constant coefficient is `1`, since every residue degree
  is positive.
- `natDegree_inducedEulerPolynomial`: if every `w | v` has ramification index `1`, its degree is
  `∑_w f(w|v) = [E' : E]` (`finitePlacesAbove_sum_ramification_inertia`). Each factor has degree
  `f(w|v)` because `χ_w(ϖ_w) ≠ 0`.
- `inducedEulerPolynomial_eq_of_isUniformizerFamily`: if `χ` is unramified at every `w | v`, it
  does not depend on the family of uniformizers
  (`HeckeCharacter.finiteComponent_eq_of_valued_eq`).
- `eventually_isUnramifiedAbove`: at almost every `v`, `E'/E` and `χ` are unramified above `v`
  (`IsUnramifiedAbove`). A Hecke character is unramified outside a finite set
  (`HeckeFunctionalEquation.exists_finset_isUnramifiedAt`), and `E'/E` is unramified above almost
  every place (`eventually_ramificationIdx_eq_one`). The finite set of places of `E'` where `χ`
  is ramified has finite image under `w ↦ w.under`, so almost every place of `E` has no such place
  above it (`Langlands.Unramified.SpectralSystem.eventually_avoidsAbove`).
- `exists_isUniformizerFamily`: every place has a family of uniformizers above it
  (`exists_uniformizer`).

## The spectral system

- `Langlands.Unramified.Eigenvalues.exists_eulerPolynomial_of_natDegree_eq`: a complex
  polynomial with constant coefficient `1` and degree `n` is the Euler polynomial of `n` nonzero
  complex numbers (`Eigenvalues.exists_eulerPolynomial`).
- `Langlands.Unramified.SpectralSystem.exists_isWeakInductionOf`: for `n = [E' : E]` there is
  `t : SpectralSystem (FinitePlace E) n` with `t.IsWeakInductionOf χ`. Its exceptional set is the
  finite set of places where `IsUnramifiedAbove χ v` fails. Elsewhere its spectrum is a multiset
  whose Euler polynomial is the induced Euler polynomial for a chosen family of uniformizers.
  Independence of the uniformizers gives the comparison for every family.
