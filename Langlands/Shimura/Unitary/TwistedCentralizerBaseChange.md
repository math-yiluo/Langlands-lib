# Twisted centralizer subalgebras under base change

Let `k` be a field, `C` a `k`-algebra, `Φ : C ≃ₐ[k] C` an algebra automorphism, `u ∈ C`, and `T`
a commutative `k`-algebra. The twisted centralizer subalgebra
`twistedCentralizerSubalgebra Φ u = {v | u Φ(v) = v u}` (in `CentralExchangeTwisted`) commutes
with the base change `T ⊗[k] -`.

## Results

- `baseChangeAlgEquiv T Φ` is the `T`-algebra automorphism `id_T ⊗ Φ` of `T ⊗[k] C`
  (`baseChangeAlgEquiv_tmul`).
- `twistedCentralizerBaseChangeHom T Φ u` is the `T`-algebra map
  `T ⊗[k] (twisted centralizer of u) → T ⊗[k] C` induced by the inclusion
  (`twistedCentralizerBaseChangeHom_tmul`). It is injective
  (`twistedCentralizerBaseChangeHom_injective`), because every module over the field `k` is
  flat (`Module.Flat.lTensor_preserves_injective_linearMap`).
- `twistedCentralizerLeft Φ u` is the `k`-linear map `v ↦ u Φ(v)`. Its base change is
  `v ↦ (1 ⊗ u)(id ⊗ Φ)(v)` (`lTensor_twistedCentralizerLeft_apply`), and the base change of right
  multiplication by `u` is right multiplication by `1 ⊗ u` (`lTensor_mulRight_apply`).
- `range_twistedCentralizerBaseChangeHom`: the range of the inclusion is the twisted centralizer
  subalgebra of `1 ⊗ u` for `id_T ⊗ Φ`. One inclusion is checked on pure tensors. For the other,
  the twisted centralizer is the equalizer of `v ↦ u Φ(v)` and `v ↦ v u`, and base change along
  the flat module `T` preserves equalizers (`Module.Flat.eqLocus_lTensor_eq`).
- `twistedCentralizerBaseChangeEquiv T Φ u` is the resulting `T`-algebra isomorphism
  `T ⊗[k] (twisted centralizer of u) ≃ₐ[T] (twisted centralizer of 1 ⊗ u)`
  (`twistedCentralizerBaseChangeEquiv_apply`).

With `Φ` the identity this describes the base change of an ordinary centralizer of an element.

## Use

The centralizer of a semisimple point of a split chart, and the Frobenius twisted centralizer
of a point of `G(L)`, are given over every test algebra `R` as units of twisted centralizer
subalgebras over `ℚ_p ⊗ R` or `L ⊗ R`. This module identifies these with `R ⊗ C`, for the
centralizer algebra `C` over `ℚ_p`, naturally in `R`. That description of the functor of points
is what `SemisimpleUnitsSplitRankStatement` needs to compute the split ranks of models of these
centralizers. Those split ranks give the sign `(-1)^{r_x - r_δ}` of the singular orbital
identity.
