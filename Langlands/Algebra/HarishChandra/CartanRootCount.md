# Dimension of a reductive Lie algebra: rank plus number of roots

The module `Langlands.Algebra.HarishChandra.CartanRootCount` proves the dimension count of the
root space decomposition: a reductive Lie algebra has dimension equal to the dimension of a
Cartan subalgebra plus the number of roots. See, for example, J. E. Humphreys, *Introduction to
Lie Algebras and Representation Theory*, §8, for the semisimple case.

Let `L` be a finite-dimensional Lie algebra over a field `k`, let `H` be a Cartan subalgebra, and
write `weightSpace L α` for the weight space of a function `α : H → k` (Mathlib's
`LieModule.weightSpace`). The roots are the nonzero `α` whose weight space is nonzero.

- `CartanRootDecomposition.finrank_eq`: if `H` comes with a `CartanRootDecomposition` (from
  `Langlands.Algebra.HarishChandra.ReductiveCartanRoots`), then

      finrank k L = finrank k H + Nat.card {α : H → k // α ≠ 0 ∧ weightSpace L α ≠ ⊥}.

  Of the properties of a `CartanRootDecomposition`, the proof uses three: the zero weight space
  is `H`, the weight spaces span `L`, and every root space is a line. This needs no hypothesis on
  `k` beyond being a field.
- `finrank_eq_finrank_cartan_add_card`: the same formula for every Cartan subalgebra when `k` is
  algebraically closed of characteristic zero and the radical of `L` is central
  (`LieAlgebra.HasCentralRadical`, i.e. `L` is reductive). It applies the first result to
  `cartanRootDecomposition H`.

## Proof

Weight spaces for distinct weights are independent. This is Mathlib's
`LieModule.iSupIndep_genWeightSpace` for the generalized weight spaces, which contain the weight
spaces (`LieModule.weightSpace_le_genWeightSpace`). Together with the spanning property, `L` is
the internal direct sum of the weight spaces
(`DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top`). Collecting a basis of each weight
space gives a basis of `L` indexed by pairs `(α, i)` with `i < finrank (weightSpace L α)`. These
pairs split into those with `α = 0`, which are as many as `finrank H` because the zero weight
space is `H`, and those with `α ≠ 0`. A pair with `α ≠ 0` has a nonzero weight space, which is a
line, so `i = 0`. Hence the pairs with `α ≠ 0` correspond bijectively to the roots.
