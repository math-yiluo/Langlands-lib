# Group objects represented through a functor and a counit

This module transports a group law along a representation of the functor
`T ↦ Hom(F T, G)`. Let `C` and `D` be cartesian monoidal categories whose
morphisms lie in the same universe. Let `F : C ⥤ D` be a functor, `G` a
group object of `D`, `W` an object of `C` and `ε : F W ⟶ G` a morphism.
The standing hypothesis `h` says that for every object `T` of `C` the map

```text
(T ⟶ W)  →  (F T ⟶ G),    p ↦ F.map p ≫ ε
```

is bijective. So `W` represents `T ↦ Hom(F T, G)` with counit `ε`.

This is the categorical form of the remark in S. Bosch, W. Lütkebohmert and
M. Raynaud, *Néron models*, Springer, 1990, §7.6, printed p. 192 (PDF
p. 199; registered as `bosch-lutkebohmert-raynaud-1990-neron-models`). There
the Weil restriction of a group scheme is a group scheme because the functor
`T ↦ X'(T ×_S S')` it represents is group-valued. The module states this for
an arbitrary functor `F`; base change of schemes is the case used in the
Library.

## Declarations

All declarations are in the namespace
`Langlands.CategoryTheory.CounitRepresentedGroupObject`.

- `pointsFunctor F G`: the presheaf of groups `F.op ⋙ yonedaGrpObj G`,
  sending `T` to the group `F T ⟶ G` under the pointwise law of `G`.
- `representableBy F G W ε h`: the representation of the underlying
  set-valued functor by `W`. Its bijection on `T` is
  `p ↦ F.map p ≫ ε` (`representableBy_homEquiv`). Naturality follows from
  `F.map_comp`.
- `grpObj F G W ε h`: the group object structure on `W` given by Mathlib's
  `GrpObj.ofRepresentableBy` from this representation.
- `map_mul_comp`: for this structure,
  `F.map μ[W] ≫ ε = lift (F.map (fst W W) ≫ ε) (F.map (snd W W) ≫ ε) ≫ μ[G]`.
  The multiplication of `W` corresponds under the bijection, at
  `T = W ⊗ W`, to the product of the two projections.
- `map_one_comp`: `F.map η[W] ≫ ε = toUnit (F (𝟙_ C)) ≫ η[G]`, the analogous
  statement for the unit at `T = 𝟙_ C`.
- `isCommMonObj`: if `C` and `D` are braided and `G` is commutative, then
  `W` with this structure is commutative. The two composites
  `(β_ W W).hom ≫ μ[W]` and `μ[W]` have the same image under the injective
  map `q ↦ F.map q ≫ ε`. By `map_mul_comp` both images are products of the
  images of the two projections, taken in the two orders, and these agree
  because the group `F (W ⊗ W) ⟶ G` is commutative.
- `isMonHom`: if `F` is monoidal, then `ε` is a monoid homomorphism from
  `F W`, with the group structure induced by `F` from `W`, to `G`. The unit
  condition follows from `map_one_comp` and the uniqueness of maps to the
  terminal object. The multiplication condition follows from
  `map_mul_comp` and the compatibility of the monoidal structure map of `F`
  with the product projections (`Functor.Monoidal.μ_fst`,
  `Functor.Monoidal.μ_snd`).

The group structure is a definition (`grpObj` is an `abbrev`, not a
global instance). Later statements about it bind it with `letI`.
