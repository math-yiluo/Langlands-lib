# Ramification index one in towers of local rings

The module `Langlands.AlgebraicGeometry.RamificationIndexOneTower` proves that a local
homomorphism of ramification index one, composed with a local homomorphism under which
the source maximal ideal generates the target maximal ideal and the residue field extension
is separable algebraic, still has ramification index one. Ramification index one is the predicate
`Langlands.AlgebraicGeometry.IsRamificationIndexOne` of the Library module
`Langlands.AlgebraicGeometry.DvrSmootheningStatement`. For `R → R'` it asks that the
maximal ideal of `R` generate that of `R'` and that the residue field of `R'` be
geometrically reduced over that of `R`.

## Source

Bosch, Lütkebohmert and Raynaud, *Néron Models* (literature ID
`bosch-lutkebohmert-raynaud-1990-neron-models`), §7.2, the paragraph after the proof of
Theorem 1 (printed p. 177). There the authors take a discrete valuation ring `R''` of
ramification index 1 over `R'`, where `R'` has ramification index 1 over `R`, and infer
that `R''` has ramification index 1 over `R`. The module proves the composition rule
for local rings with a separable algebraic residue extension (`Algebra.IsSeparable`)
in the first step `R → R'`. This is the residue-field hypothesis of
`Langlands.AbelianScheme.NeronModelRamificationIndexOneBaseChangeStatement`.

## Declarations

All declarations are in the namespace `Langlands.AlgebraicGeometry`.

- `isGeometricallyReduced_of_isSeparable_of_isGeometricallyReduced k E F` applies to fields
  `k ⊆ E` and an `E`-algebra `F` with a compatible `k`-algebra structure (`IsScalarTower k E F`).
  If `E` is separable algebraic over `k` and `F` is geometrically reduced over `E`, then
  `F` is geometrically reduced over `k`.
- `isRamificationIndexOne_of_isScalarTower R S T` applies to local rings `R`, `S`, `T` with
  local algebra maps `R → S`, `S → T`, `R → T` forming a scalar tower. If
  `(maximalIdeal R).map (algebraMap R S) = maximalIdeal S`, the residue field of `S` is
  separable over that of `R`, and `IsRamificationIndexOne S T`, then
  `IsRamificationIndexOne R T`.

## Proofs as implemented

`isGeometricallyReduced_of_isSeparable_of_isGeometricallyReduced`. By
`Algebra.isGeometricallyReduced_field_iff` it suffices that `F ⊗[k] k̄` is reduced, where
`k̄` is the algebraic closure of `k`. A separable algebraic extension is geometrically
reduced (`Algebra.IsGeometricallyReduced.of_isSeparable`, from the StacksFrontier module
`StacksFrontier.RingTheory.GeometricallyReduced.TensorProduct`), so `k̄ ⊗[k] E` is
reduced, and so is `E ⊗[k] k̄` by commutativity of the tensor product. Since `F` is
geometrically reduced over `E`, the instance `isReduced_tensorProduct` of that module
makes `(E ⊗[k] k̄) ⊗[E] F` reduced, and hence `F ⊗[E] (E ⊗[k] k̄)` too. Cancelling the
base change (`Algebra.TensorProduct.cancelBaseChange`) identifies the last ring with
`F ⊗[k] k̄`, which is therefore reduced.

`isRamificationIndexOne_of_isScalarTower`. The ideal condition follows from
`algebraMap R T = (algebraMap S T).comp (algebraMap R S)` and `Ideal.map_map`: the
image of `𝔪_R` in `T` is the image of `𝔪_S`, which is `𝔪_T`. The residue fields of
`R`, `S` and `T` form a scalar tower, so the previous lemma, applied to the residue
fields, gives the condition on residue fields.
