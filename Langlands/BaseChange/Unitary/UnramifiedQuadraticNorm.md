# Norms from an unramified quadratic extension of local fields

The module `Langlands.BaseChange.Unitary.UnramifiedQuadraticNorm` describes the norms of an
unramified quadratic extension of nonarchimedean local fields of characteristic zero, given
by a field automorphism.

## Definitions

- `fixedFieldAlgEquiv c : B ≃ₐ[fixedField c] B` is a ring automorphism `c` of a field `B`,
  regarded as an automorphism over its fixed field.

## Results

- `algebraMap_norm_fixedField`: if `B` has characteristic zero and the fixed field `K` of
  `c` has `[B : K] = 2`, then
  `N_{B/K}(y) = y · c(y)` in `B`. The extension `B / K` is Galois with group `{1, c}`, and
  `Algebra.norm_eq_prod_automorphisms` gives the norm as the product over this group.
- `discreteValuation_conj`: a ring automorphism `c` of a nonarchimedean local field with
  `c` and `c⁻¹` continuous preserves the normalized valuation
  `(LocalFieldData.ofInstances B).discreteValuation`.
- `exists_mul_conj_eq_iff_even_ord`: let `B` be a nonarchimedean local field of
  characteristic zero and `c` a ring automorphism with `c` and `c⁻¹` continuous and
  `IsUnramifiedQuadratic (LocalFieldData.ofInstances B) c`. That is, the fixed field has
  index two and contains an element of normalized order one. Then a nonzero `x` with
  `c x = x` has the form `y · c(y)` with `y : B` if and only if its normalized order
  `(LocalFieldData.ofInstances B).ord x` is even.

## Proof of the norm criterion

If `x = y · c(y)`, then the order of `x` is twice that of `y`, since `c` preserves the
valuation. Conversely, the fixed field `K` carries the local field structure
`fixedFieldLocalData`, and its normalized valuation is the restriction of that of `B`. The
element of `K` of order one in `B` shows that the ramification index of `B / K` is one. Local
class field theory for unramified extensions, `mem_normSubgroup_iff_of_localUnramified`,
then says that a unit of `K` is a norm from `B` if and only if its order is divisible by
`[B : K] = 2`. A norm `N_{B/K}(y)` is `y · c(y)` by `algebraMap_norm_fixedField`.
