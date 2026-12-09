# Algebraic input for the prime case

Let `R → A` be an injective finite extension of domains over `ℂ`, with `A` generated over `ℂ` by
`b : Fin N → A`. `K` and `L` are the fraction fields of `R` and `A`.

## Main results

- `finite_setOf_sum_pow_mul_eq_zero`: a nonzero vector `a` gives the nonzero polynomial
  `∑ j, a j X^j`, so only finitely many `t` satisfy `∑ j, t^j a j = 0`.
- `algHom_ext_of_generators`: two `K`-embeddings of `L` that agree on the generators `b j` are
  equal.
- `finite_setOf_not_primitive`: for all but finitely many `t : ℂ`, the element
  `∑ j, t^j • b j` generates `L` over `K`. By the primitive element criterion
  (`Field.primitive_element_iff_algHom_eq_of_eval'`, valid since `L/K` is finite separable in
  characteristic zero), a non-primitive `t` makes two distinct embeddings into an algebraic
  closure agree on `∑ j, t^j b j`. For each of the finitely many pairs of distinct embeddings
  there are finitely many such `t`.
- `exists_mul_eq_aeval`: for a primitive element `u`, every `a ∈ A` satisfies
  `r · a = q(u)` for some nonzero `r ∈ R` and `q ∈ R[T]` (bounded denominators). The proof clears
  the denominators of a polynomial over `K`.
