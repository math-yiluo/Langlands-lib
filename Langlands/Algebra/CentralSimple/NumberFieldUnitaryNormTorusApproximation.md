# Simultaneous approximation of conjugate-reciprocal polynomials

The module `Langlands.Algebra.CentralSimple.NumberFieldUnitaryNormTorusApproximation` uses the
namespace `Langlands.CentralSimple.NormTorus`.

This module carries out the approximation step in the proof of Theorem 6.28 of Platonov and
Rapinchuk, *Algebraic Groups and Number Theory* (1994), printed p. 365 (PDF p. 375),
`platonov-rapinchuk-1994-algebraic-groups-number-theory`. Once the constant term is fixed,
equations (6.44) define an affine space over the base field. The proof applies weak
approximation to coefficient coordinates and symmetrizes to satisfy those equations.

## Weak approximation at finitely many places

* `exists_algebraMap_mem_places` gives an `x ∈ F` whose image lies in a prescribed
  nonempty open set `V v` of `Global.placeCompletion F v` for every `v` in a finite set `T`
  of archimedean and finite places of the number field `F`. It applies
  `Langlands.Global.AdelicFunctoriality.exists_algebraMap_mem_open` to the finite places of `T`
  and to the prescribed sets at the infinite places, taking the whole completion for those
  outside `T`.
* `exists_vec_mem_places` extends this to open sets of `ι → F_v` with `ι` finite. Each open set
  contains a product of open sets around one of its points (`isOpen_pi_iff'`), so the scalar
  result applies in each coordinate.

## Symmetrization

For `z ∈ E`, `n` and parameters `a : ℕ → E`, `symCoeff z n a i` is `(-1)ⁿ z` for `i = 0` and
`½ (aᵢ + (-1)ⁿ z ē(a_{n-i}))` otherwise, and `symPoly z n a = Xⁿ + ∑_{i<n} symCoeff z n a i · Xⁱ`.
It is monic of natural degree `n` (`symPoly_monic`, `symPoly_natDegree`), and when `z z̄ = 1` and
`n > 0` it is conjugate-reciprocal (`symPoly_isConjRecip`). For `0 < k < n` both sides of the
relation equal `½ (a_{n-k} + (-1)ⁿ z ē(a_k))` by `((-1)ⁿ)² = 1` and `z z̄ = 1`. The cases
`k = 0` and `k = n` follow from the constant and leading coefficients.

## Coordinates

Fix an `F`-basis `b : Module.Basis (Fin 2) F E` and a commutative `F`-algebra `K`.
`coord K b w j` is the `j`-th coordinate of `w ∈ K ⊗[F] E` in the basis `1 ⊗ b j`
(`Algebra.TensorProduct.basis`). On `1 ⊗ e` it is the image of the `F`-coordinate
(`coord_one_tmul`). `symMatrix K b z` is the matrix of `w ↦ (1 ⊗ z) · c_K(w)` (`coord_mul_conj`,
`coord_one_tmul_mul_conj`), where `c_K = Algebra.TensorProduct.map (AlgHom.id K K) conj`.
`symCoords K b z n` is the symmetrization written in coordinates, an affine map of
`Fin n → Fin 2 → K`, continuous when `K` is a topological ring (`continuous_symCoords`).

* `symCoords_of_conjRecip` shows that a monic conjugate-reciprocal polynomial over `K ⊗[F] E` of
  natural degree `n` has coordinates fixed by `symCoords`. For `0 < i < n`, its coefficient is
  `(-1)ⁿ (1 ⊗ z) c_K(f_{n-i})`, and `½ (u + u) = u`.
* In `coord_symPoly`, `symParam b n x` reads the polynomial parameters from coordinates `x` in
  `F`. The coordinates of the coefficients `1 ⊗ (symPoly …)ᵢ` are `symCoords` of the images of `x`.

## The approximation theorem

For `exists_conjRecip_of_local` take `z z̄ = 1`, `n > 0`, a finite set `T` of places and a
predicate `Q` on places and polynomials over `E`. Suppose that for each `v ∈ T` there are a monic
conjugate-reciprocal `f` of natural degree `n` over `F_v ⊗[F] E` and an open set `U` of
`Fin n → Fin 2 → F_v` containing the coordinates of `f` such that `Q v g` holds for every monic
conjugate-reciprocal `g` over `E` of natural degree `n` whose coefficients `1 ⊗ gᵢ` have
coordinates in `U`. Then one monic conjugate-reciprocal `g` of natural degree `n` over `E`
satisfies `Q v g` for all `v ∈ T`.

The preimage of `U` under the continuous map `symCoords` is open and contains the coordinates
of `f` by `symCoords_of_conjRecip`. Weak approximation gives coordinates `x` in `F` whose
images lie in all these preimages. For `g = symPoly z n (symParam b n x)`, `coord_symPoly`
identifies the completed coefficients with `symCoords` of those images, so they lie in `U`.
