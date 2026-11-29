# Simultaneous approximation of conjugate-reciprocal polynomials

Module: `Langlands.Algebra.CentralSimple.NumberFieldUnitaryNormTorusApproximation`, namespace
`Langlands.CentralSimple.NormTorus`.

This module carries out the approximation step in the proof of Theorem 6.28 of Platonov and
Rapinchuk, *Algebraic Groups and Number Theory* (1994), printed p. 365 (PDF p. 375), source
`platonov-rapinchuk-1994-algebraic-groups-number-theory`: "Put `a₀ = (-1)ⁿ y` in (6.44); then for
the remaining coefficients we obtain a system of linear equations with coefficients in `K`.
Therefore, using the weak approximation property for `K`, one can find a tuple … satisfying
(6.44) … which for each `v` in `S` is sufficiently close". Instead of solving the linear system,
the proof here approximates arbitrary coefficients and then symmetrizes them.

## Weak approximation at finitely many places

* `exists_algebraMap_mem_places`: for a finite set `T` of places of a number field `F`
  (`Global.Place F`, archimedean and finite) and nonempty open sets `V v` of the completions
  `Global.placeCompletion F v`, `v ∈ T`, some `x ∈ F` has image in every `V v`. This is
  `Langlands.Global.AdelicFunctoriality.exists_algebraMap_mem_open` applied to the finite places
  of `T` and to the sets `V v` (or the whole completion) at the infinite places.
* `exists_vec_mem_places`: the same for open sets of `ι → F_v` with `ι` finite; each open set
  contains a product of open sets around one of its points (`isOpen_pi_iff'`), and the previous
  statement is applied in each coordinate.

## Symmetrization

For `z ∈ E`, `n` and parameters `a : ℕ → E`, `symCoeff z n a i` is `(-1)ⁿ z` for `i = 0` and
`½ (aᵢ + (-1)ⁿ z ē(a_{n-i}))` otherwise, and `symPoly z n a = Xⁿ + ∑_{i<n} symCoeff z n a i · Xⁱ`.
It is monic of natural degree `n` (`symPoly_monic`, `symPoly_natDegree`), and when `z z̄ = 1` and
`n > 0` it is conjugate-reciprocal (`symPoly_isConjRecip`): for `0 < k < n` both sides of the
relation equal `½ (a_{n-k} + (-1)ⁿ z ē(a_k))` after using `((-1)ⁿ)² = 1` and `z z̄ = 1`; the
cases `k = 0` and `k = n` are the constant and leading coefficients.

## Coordinates

Fix an `F`-basis `b : Module.Basis (Fin 2) F E` and a commutative `F`-algebra `K`.
`coord K b w j` is the `j`-th coordinate of `w ∈ K ⊗[F] E` in the basis `1 ⊗ b j`
(`Algebra.TensorProduct.basis`); `coord_one_tmul` computes it on `1 ⊗ e` as the image of the
`F`-coordinate. `symMatrix K b z` is the matrix of `w ↦ (1 ⊗ z) · c_K(w)` (`coord_mul_conj`,
`coord_one_tmul_mul_conj`), where `c_K = Algebra.TensorProduct.map (AlgHom.id K K) conj`.
`symCoords K b z n` is the symmetrization written in coordinates, an affine map of
`Fin n → Fin 2 → K`, continuous when `K` is a topological ring (`continuous_symCoords`).

* `symCoords_of_conjRecip`: a monic conjugate-reciprocal polynomial over `K ⊗[F] E` of natural
  degree `n` has coordinates fixed by `symCoords` (for `i ≠ 0` its coefficient equals
  `(-1)ⁿ (1 ⊗ z) c_K(f_{n-i})`, and `½ (u + u) = u`).
* `coord_symPoly`: with parameters `symParam b n x` read from coordinates `x` in `F`, the
  coordinates of the coefficients `1 ⊗ (symPoly …)ᵢ` are `symCoords` of the images of `x`.

## The approximation theorem

`exists_conjRecip_of_local`: let `z z̄ = 1`, `n > 0`, `T` a finite set of places and `Q` a
predicate on places and polynomials over `E`. Suppose that for each `v ∈ T` there are a monic
conjugate-reciprocal `f` of natural degree `n` over `F_v ⊗[F] E` and an open set `U` of
`Fin n → Fin 2 → F_v` containing the coordinates of `f` such that `Q v g` holds for every monic
conjugate-reciprocal `g` over `E` of natural degree `n` whose coefficients `1 ⊗ gᵢ` have
coordinates in `U`. Then one monic conjugate-reciprocal `g` of natural degree `n` over `E`
satisfies `Q v g` for all `v ∈ T`. Proof: the preimage of `U` under the continuous map
`symCoords` is open and contains the coordinates of `f` (`symCoords_of_conjRecip`); weak
approximation gives coordinates `x` in `F` lying in all these preimages, and
`g = symPoly z n (symParam b n x)` has coordinates `symCoords` of `x` (`coord_symPoly`), which
lie in `U`.
