# Common subfields of paired factors and matrix factors over local fields

This module works in the setting of `Langlands.Algebra.ScalarExtensionFactors`: `F` is a
field, `K i` (for `i` in a finite type `ι`) are fields with `F`-algebra structures, `d i`
are natural numbers, `A` is an `F`-algebra, and

`c : Subalgebra.center F A ≃ₐ[F] Subalgebra.center F (MatrixProduct K d)`

identifies the center of `A` with the center of `∏ᵢ M_{dᵢ}(Kᵢ)`. The paired factors
`PairedFactor c i` are the corner rings of `A` at the central idempotents corresponding
to the factors of the matrix product; each is a `K i`-algebra. All types `F`, `K i`, `A`
and the fields `T i` below lie in one universe.

## Existence of a common subfield in one factor

- `exists_common_subfield_pairedFactor`: assume `[K i : F]` is finite for every `i`,
  `e : E ⊗[F] A ≃ₐ[E] E ⊗[F] MatrixProduct K d` is an `E`-algebra isomorphism for a field
  extension `E/F` that agrees with `c` on centers (`hc`), `d i ≠ 0`, and `K i` is a
  nonarchimedean local field. Then there is a field `T` with `finrank (K i) T = d i`
  together with `K i`-algebra homomorphisms `T → M_{dᵢ}(Kᵢ)` and `T → PairedFactor c i`.

  Proof: by `finrank_pairedFactor` the factor has dimension `dᵢ²` over `K i`, which is
  positive, so it is finite-dimensional. It is central by `isCentral_pairedFactor` and
  simple by `isSimpleRing_pairedFactor`. Then
  `Langlands.CentralSimple.exists_common_field_algHom_of_finrank` applies.

## The product of the factor embeddings

Let `T i` be fields that are `K i`-algebras, with compatible `F`-algebra structures
(`IsScalarTower F (K i) (T i)`).

- `commonSubfieldToAlgebra c ιA`: given `K i`-algebra homomorphisms
  `ιA i : T i → PairedFactor c i`, the `F`-algebra homomorphism `∏ᵢ Tᵢ → A` obtained by
  applying `ιA i` in each coordinate and then the inverse of the decomposition
  `pairedFactorAlgEquiv c : A ≃ₐ[F] ∏ᵢ PairedFactor c i`.
  `commonSubfieldToAlgebra_apply` records that its `i`-th paired component at `t` is
  `ιA i (t i)`.
- `commonSubfieldToMatrix ιM`: given `K i`-algebra homomorphisms
  `ιM i : T i → M_{dᵢ}(Kᵢ)`, the `F`-algebra homomorphism `∏ᵢ Tᵢ → ∏ᵢ M_{dᵢ}(Kᵢ)` applying
  `ιM i` in each coordinate.

Both maps are compatible with `c` on the scalars `∏ᵢ Kᵢ ⊆ ∏ᵢ Tᵢ`. For `k : ∀ i, K i`,
write `z = ∑ᵢ matrixFactorScalar F i (k i)`, the central element of the matrix product
with the scalar matrix `k i` in the factor `i`.

- `commonSubfieldToMatrix_algebraMap`: the image of `(algebraMap (K i) (T i) (k i))ᵢ`
  in the matrix product is `z`. In each coordinate both sides are the scalar matrix of
  `k i`.
- `commonSubfieldToAlgebra_algebraMap`: the image of `(algebraMap (K i) (T i) (k i))ᵢ`
  in `A` is `c⁻¹ z`. Both sides are compared after `pairedFactorAlgEquiv c`. In the
  coordinate `j`, the left side is the scalar `k j` of `PairedFactor c j`, which is by
  definition the `j`-th component of `c⁻¹ (matrixFactorScalar F j (k j))`. The terms of
  the sum with `i ≠ j` contribute zero
  (`pairedFactorRingEquiv_symm_matrixFactorScalar_of_ne`): `c⁻¹` of the scalar supported
  at `i` equals itself times the idempotent `pairedIdempotent c i`, whose `j`-th
  component is zero.

Together these give one commutative algebra `∏ᵢ Tᵢ` embedded in `A` and in the matrix
product, the two embeddings agreeing on the centers through `c`. Its unit group is the
candidate for a common elliptic torus of the two unit groups; ellipticity and
maximality are not proved here. Such a common torus is the starting point
of the perturbation argument at a singular element in Clozel, *The fundamental lemma for
stable base change* (1990), §7, where the twisted centralizer is an inner form of the
ordinary one with the same center (Arthur–Clozel, *Simple algebras, base change, and the
advanced theory of the trace formula*, 1989, Chapter 1, §3). The module itself proves
only the algebraic statements above.
