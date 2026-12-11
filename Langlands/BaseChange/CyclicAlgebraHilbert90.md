# Hilbert's Theorem 90 for cyclic algebras

The module `Langlands.BaseChange.CyclicAlgebraHilbert90` proves the multiplicative form of
Hilbert's Theorem 90 for a cyclic algebra in the sense of `IsCyclicAlgebra`. Here `E` is a
finite reduced commutative `F`-algebra of dimension `l` with an `F`-automorphism `σ` of
order `l` whose fixed elements are exactly those of `F` (Henniart–Lemaire, I.2.1). Products
of fields are allowed.

## Statements

- `IsCyclicAlgebra.exists_unit_div_sigma_eq_of_prod_eq_one`: if `hσ : IsCyclicAlgebra σ l`
  and `x : Eˣ` satisfies `∏_{i < l} σ^i(x) = 1`, then `x = y / σ(y)` for some `y : Eˣ`.
- `IsCyclicAlgebra.exists_unit_div_sigma_eq_of_algebraNorm_eq_one`: the same conclusion
  when `Algebra.norm F x = 1`.

## Proof

The first statement is the case `n = 1` of part (2) of the norm lemma `cyclicNormLemma`
(Henniart–Lemaire): invertible matrices with equal cyclic norms are `σ`-conjugate. A unit
`x` of `E` is viewed as a `1 × 1` invertible matrix. Its cyclic norm is the scalar
`∏_{i < l} σ^i(x) = 1`, the cyclic norm of the identity. The norm lemma gives a matrix `X`
with `X⁻¹ · x · σ(X) = 1`, and the entry `y` of `X` satisfies `x = y / σ(y)`. The private maps
`entryHom` and `scalarUnit` pass between units and `1 × 1` matrices. The second statement
follows from the first, because `IsCyclicAlgebra.prod_powers_eq_algebraMap_norm` identifies
the cyclic product with the image of `Algebra.norm F x` in `E`.
