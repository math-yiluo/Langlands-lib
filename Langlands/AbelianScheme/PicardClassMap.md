# Points of Picard schemes as classes of line bundles

The module `Langlands/AbelianScheme/PicardClassMap.lean` turns line bundles
into points of schemes representing Picard functors of the `weil-conjectures`
package, and records how these points behave under base change, products and
triviality. It is an internal derivation from the package's results on the
Picard functor (`WeilConjectures/AlgebraicGeometry/Picard/Group.lean` and
`Jacobian.lean`). All declarations are in the namespace
`Langlands.AbelianScheme`.

The Picard functor `picardFunctor f` of `f : X ⟶ S` is the fppf
sheafification of `T ↦ Pic(X ×_S T)` on schemes over `S`, and
`toPicardFunctor f` is the sheafification map. For `f` with a section and
`𝒪_T ≅ f_{T,*} 𝒪_{X_T}` for every `T`, the package proves exactness of
`0 → Pic T → Pic(X_T) → Pic_{X/S}(T) → 0`
(`range_pic_mapHom_snd_eq_ker_toPicardFunctorHom`,
`surjective_toPicardFunctorHom`).

## Classes in the Picard scheme

Let `e : (picardFunctor f).obj.RepresentableBy A` represent the Picard functor
by a group object `A` over `S`, and let `IsPicardMul f e` say that the group
law of `A` corresponds to the tensor product of line bundles.

- `picardClass e T L : T ⟶ A`: the point of `A` classifying the image of a line
  bundle `L` on `X ×_S T` in `Pic_{X/S}(T)`.
- `picardClass_map`: for `a : T' ⟶ T`, the class of the pullback of `L` along
  `X ×_S T' ⟶ X ×_S T` is `a ≫ picardClass e T L`.
- `picardClass_mul`, `picardClass_one`: under `IsPicardMul f e`, the class of
  `L * M` is the product of the classes and the class of `1` is `1`.
- `picardClass_eq_one_iff`: if also `𝒪_T ≅ f_{T,*} 𝒪_{X_T}` for every `T`
  (hypothesis `hf`), the class of `L` is `1` exactly when `L` is pulled back
  from `T` along the projection `X ×_S T ⟶ T`.
- `picardClass_eq_iff`: under the same hypotheses, `L` and `M` have the same
  class exactly when `L = M * pr_T^* N` for some line bundle `N` on `T`.
- `picardClass_surjective`: if `f` has a section and `hf` holds, every point
  `T ⟶ A` is the class of a line bundle on `X ×_S T`.

## Classes in the Jacobian

Let `c : C ⟶ Spec k` be a curve over a field and let
`r : (picardFunctorDegree c 0).obj.RepresentableBy J` represent the degree-zero
Picard functor (the fppf sheafification of the subfunctor
`picardSubfunctorDegree c 0` of line bundles of degree zero on every geometric
fibre) by a group object `J`, with `IsPicardZeroMul c r` saying that the group
law corresponds to the tensor product.

- `degreeZeroClass r T x : T ⟶ J`: the point of `J` classifying a line bundle
  `x` of fibrewise degree zero on `C ×_k T`, given as an element of
  `(picardSubfunctorDegree c 0).toFunctor.obj (op T)`.
- `degreeZeroClass_map`: compatibility with base change `a : T' ⟶ T`.
- `picardFunctorDegreeι_degreeZeroClass`: the image of the class in
  `Pic_{C/k}(T)` is the image of the line bundle.
- `degreeZeroClass_eq_iff`: two classes agree exactly when the line bundles
  have the same image in `Pic_{C/k}(T)`.
- `degreeZeroClass_mul`, `degreeZeroClass_one`: under `IsPicardZeroMul c r`,
  products and the trivial bundle.
- `degreeZeroClass_eq_one_iff`: for `c` smooth of relative dimension one and
  proper, with `𝒪_T ≅ c_{T,*} 𝒪_{C_T}` for every `T`, the class is `1` exactly
  when the line bundle is pulled back from `T`.
- `exists_degreeZeroClass_eq`: for `c` proper and locally of finite
  presentation with a section and `𝒪_T ≅ c_{T,*} 𝒪_{C_T}` for every `T`,
  every point `T ⟶ J` is the class of a line bundle of fibrewise degree zero.

## Proofs

`picardClass` and `degreeZeroClass` are `e.homEquiv.symm` (respectively
`r.homEquiv.symm`) applied to the sheafification map, so base change follows
from the naturality of the sheafification map and
`Functor.RepresentableBy.comp_homEquiv_symm`. Multiplicativity is the
hypothesis `IsPicardMul` (respectively `IsPicardZeroMul`); the identity follows
from `1 * 1 = 1` and cancellation in the group of points. The triviality
criteria rewrite with the package's exactness theorem
`range_pic_mapHom_snd_eq_ker_toPicardFunctorHom`; `picardClass_eq_iff` applies
`picardClass_eq_one_iff` to `M⁻¹ * L`. Surjectivity uses
`surjective_toPicardFunctorHom`. For `exists_degreeZeroClass_eq`, a point of
`J` gives an element of `Pic_{C/k}(T)` through the inclusion
`picardFunctorDegreeι c 0`; it is the image of a line bundle `L` by
surjectivity, `L` has fibrewise degree zero because the package's degree
`picardDegree` is compatible with `toPicardFunctor` and with
`picardFunctorDegreeι`, and the class of `L` is the given point because
`picardFunctorDegreeι c 0` is injective on `T`-points
(`injective_picardFunctorDegreeι_app`).
