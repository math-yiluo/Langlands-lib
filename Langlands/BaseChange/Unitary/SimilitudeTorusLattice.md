# Valuation coordinates of the diagonal torus of a similitude group

Module: `Langlands.BaseChange.Unitary.SimilitudeTorusLattice`.

For a similitude model `C` (`SimilitudeModel S n`), the diagonal torus `C.T` consists of the
similitudes whose matrix components are diagonal. The Library measures an element `t` of
`C.T` by its diagonal orders `C.diagonalOrd t w i`, the normalized order of the `i`-th
diagonal entry in the component field `B w` (`SimilitudePrincipalSeries`). This module gives
these orders as homomorphisms, identifies the hyperspecial part of the torus by them, and
produces enough torus elements to realize every admissible family of orders.

## Orders

- `ord_c`: the conjugation `c w : B (bar w) → B w` of the unitary datum preserves the
  normalized order.
- `diagonalOrd_eq_ord`, `toPi_diag_mul`, `toPi_diag_ne_zero`: the diagonal entries of an
  element of `C.T` in the product coordinates `C.toPi` are nonzero and multiply entrywise.
- `diagonalOrdHom w i : Additive C.T →+ ℤ`, with `diagonalOrd_mul_apply`,
  `diagonalOrd_one_apply`, `diagonalOrd_inv_apply`.
- `mem_integers_and_inv_iff`: for `x * y = 1` in a local field, `x` and `y` are both integral
  exactly when the order of `x` is zero.
- `mem_K_iff_diagonalOrd`: an element of `C.T` lies in the hyperspecial subgroup `C.K`
  exactly when all its diagonal orders vanish.

## Symmetric diagonal elements

Write `ι(w, i) = (bar w, rev i)` for the involution of matrix positions. For a family `a` of
units, `symmetricEntries a` is the diagonal family `a · (c ∘ a ∘ ι)⁻¹`. The diagonal matrices
`piDiagonal (symmetricEntries a)` satisfy the similitude equation with multiplier one
(`twistPi_piDiagonal_symmetricEntries`, using `twistPi_piDiagonal` and `conjUnits_conjUnits`),
so they define elements `symmetricElement a` of `C.T` (`symmetricElement_mem_T`,
`toPi_symmetricElement`) whose orders are `ord a - ord (a ∘ ι)`
(`diagonalOrd_symmetricElement`). With `uniformizerPowers k` (uniformizer powers with
exponents `k`), `latticePoint k` is an element of `C.T` with diagonal orders
`k w i - k (bar w) (rev i)` (`diagonalOrd_latticePoint`).

## Torus charts

`TorusChart B` identifies the torus of Borel data `B` with `C.T` by a surjective homomorphism
`incl` matching the torus level with the hyperspecial part. For torus coordinates `Tc` of
`B`, `latticeOrd w i : Tc.Lattice →+ ℤ` is the order at `(w, i)` of the uniformizer value of a
cocharacter. The module proves:

- `latticeOrd_valuation`: the lattice orders of the valuation of a torus element are its
  diagonal orders;
- `latticeOrd_injective`: a cocharacter is determined by its lattice orders;
- `exists_latticeOrd_eq`: every family `k - k ∘ ι` of integers is the family of lattice orders
  of a cocharacter.

## Provenance

These are coordinate computations for the diagonal torus of the unramified unitary similitude
groups of Labesse (Duke Math. J. 61, 1990): an element of the torus is determined up to
the hyperspecial part by the orders of its diagonal entries, and the entries at the positions
`(w, i)` and `ι(w, i)` are related by the similitude equation. The formulation through
`TorusChart` and `latticeOrd` is the Library's own.
