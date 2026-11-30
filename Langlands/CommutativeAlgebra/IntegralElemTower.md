# Integrality along a composite with an integral map

Module `Langlands.CommutativeAlgebra.IntegralElemTower`. Let `f : R →+* A` be an integral ring
homomorphism of commutative rings and `i : A →+* B`. An element of `B` is integral over `A`
(via `i`) if and only if it is integral over `R` (via `i ∘ f`). This is the transitivity of
integrality, stated for ring homomorphisms rather than algebra structures.

- `isIntegralElem_comp`: if `f` is integral and `x` is integral over `A` via `i`, then `x` is
  integral over `R` via `i ∘ f`. The proof equips `A` and `B` with the algebra structures of `f`
  and `i` and applies Mathlib's `isIntegral_trans`.
- `isIntegralElem_iff`: for `h : R →+* B` agreeing pointwise with `i ∘ f`, integrality over `A`
  via `i` is equivalent to integrality over `R` via `h`. The converse direction is Mathlib's
  `RingHom.IsIntegralElem.of_comp`.
- `mem_iff_isIntegralElem`: if a subring `C` of `B` consists exactly of the elements integral
  over `R` via `h`, it consists exactly of the elements integral over `A` via `i`. Thus the
  integral closure of `R` in `B` is also the integral closure of `A`.
