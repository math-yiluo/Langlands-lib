# Monomial matrices and the Bruhat normal form

This module proves the Bruhat decomposition of `GL_n(K)` over a field `K` in its normal form
and the consequences used to transport it to subgroups.

## Monomial matrices

`GeneralLinear.IsMonomial m` says that `m = diagonalUnits d * permutation σ` for some units
`d` and permutation `σ`; `isMonomial_iff_support` characterizes this by one nonzero entry in
each row and column. Monomial matrices are closed under products and inverses
(`isMonomial_mul`, `isMonomial_inv`), conjugation by a monomial matrix permutes diagonal
entries (`isDiag_monomial_conj`), and a matrix commuting with a diagonal matrix with
distinct entries is diagonal (`isDiag_of_comm_diagonalUnits`, with the entrywise forms
`eq_zero_of_comm_diagonalUnits` and `comm_diagonalUnits_of_eq_zero`).

## Normal form

`BruhatNormalForm.exists_normalForm`: every `g ∈ GL_n(K)` is `u * m * v` with `u, v` upper
unipotent, `m` monomial and `m v m⁻¹` lower unipotent. `normalForm_unique`: these three
factors are unique. Existence comes from the Library's upper Bruhat cells
(`exists_mem_upperBruhatCell`); uniqueness compares two factorizations: the monomial parts
agree since the Bruhat cells are disjoint (`upperBruhatCell_index_eq`), the diagonal parts
agree because an upper unipotent diagonal matrix is `1`
(`diagonalUnits_eq_one_of_mem_upperUnipotent`), and the unipotent parts agree by the
injectivity of the cell coordinates (`UpperBruhatCoordinates.upperBruhatCellMap_injective`).

The `pi_` versions (`IsPiMonomial`, `piUpper`, `piLower`, `piTriangular`,
`pi_exists_normalForm`, `pi_normalForm_unique`) hold componentwise in a product
`∏_s GL_n(L_s)`.

## Fixed points

`NormalFormFixed.fixed_of_normalForm`: if an automorphism `θ` of the product preserves the
upper unipotent, lower unipotent and monomial elements and fixes `g` up to a central
scalar, then by uniqueness it fixes the three normal form factors of `g` up to the same
scalar on the monomial factor. `fixed_of_factorization` is the analogous statement for a
factorization `g = a b` with `a ∈ A`, `b ∈ B`, `A ⊓ B = ⊥` and `θ` preserving `A` and `B`.
These statements put the normal form factors of an element of a subgroup defined as a fixed
point set (such as a similitude group) inside that subgroup.

The Bruhat decomposition of `GL_n` is classical; see Borel, *Linear Algebraic Groups*,
§14.12 and §21.15, for the reductive case.
