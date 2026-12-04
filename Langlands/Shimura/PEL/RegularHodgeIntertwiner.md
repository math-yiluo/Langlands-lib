# Right multiplication and regular Hodge summands

Let `B` be a real algebra with two complex structures `h, k : ℂ →ₐ[ℝ] B` on its right regular module, and let `u` be a unit of `B` with `h(i) u = u k(i)`. Right multiplication by `1 ⊗ u` on `ℂ ⊗ B` carries the `i`-eigensummand of `h` onto the `i`-eigensummand of `k` (`rightUnitHodgeEquiv`). Right multiplication commutes with every left multiplication, so this complex-linear equivalence intertwines left multiplication by every element of `ℂ ⊗ B` (`rightUnitHodgeEquiv_left`). These statements need no finiteness hypothesis.

If `B` is finite-dimensional over `ℝ`, the two left-multiplication endomorphisms are conjugate by this equivalence and therefore have equal characteristic polynomials (`charpoly_eq_of_rightUnit`).

This is the regular-module instance of the comparison of complex module structures in R. E. Kottwitz, *Points on some Shimura varieties over finite fields* (1992), §4, Lemma 4.2 (printed pp. 387–388), which is used again in §8 (printed pp. 398–399). The determinant on the summand where `ℂ` acts through the identity, whose invariance under such module isomorphisms is recorded here for single elements, is defined in §5, printed pp. 389–390.
