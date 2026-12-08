# Multiplication by a scalar over a terminal object on sheaves of modules

Let `S` be a sheaf of rings on a site whose underlying category has a terminal object, given
as an initial object `T` of the opposite category. Assume every ring of sections of `S` is
commutative. A section `a` of `S` over `T` then acts on every sheaf of `S`-modules by an
endomorphism. This module defines that endomorphism and shows it is compatible with direct and
inverse image of modules. The commutativity hypothesis is passed as an explicit argument `hS`,
because the sheaf takes values in `RingCat`.

## The endomorphism

`smulEnd hT hS M a : M ⟶ M` is multiplication by the restriction of `a`. On sections over `Y`
it is `m ↦ a|_Y • m` (`smulEnd_val_app`). It is linear over the sections of `S` because those
rings are commutative. It commutes with restriction because the restrictions of `a` are
compatible: any two maps from `T` agree.

- `smulEnd_comp`: multiplication by `a` commutes with every morphism of sheaves of modules,
  since morphisms are linear on sections.
- `smulEnd_eq_zero_iff`: multiplication by `a` is zero exactly when every restriction `a|_Y`
  annihilates every section over `Y`.
- `smulEnd_eq_zero_of_iso`: if multiplication by `a` vanishes on a module, it vanishes on every
  isomorphic module, by `smulEnd_comp`.

## Direct and inverse image

Let `ψ : S ⟶ F_* R` be a morphism of sheaves of rings along a continuous functor `F`, where
every ring of sections of the sheaf of rings `R` on the target site is commutative too
(hypothesis `hR`, used to define multiplication by sections of `R`). Let `T'` be an initial
object of the opposite category of the target site. Let `b` be a section of `R` over `T'` whose
restriction to `F Y` is `ψ` of the restriction of `a` to `Y`, for every `Y` (hypothesis `hab`).
The two statements about inverse image also assume that direct image `pushforward ψ` is a right
adjoint (instance `(pushforward ψ).IsRightAdjoint`), so that `pullback ψ` and
`pullbackPushforwardAdjunction ψ` are defined.

- `pushforward_map_smulEnd`: direct image along `ψ` sends multiplication by `b` to
  multiplication by `a`. On sections over `Y` both act on the sections of the module over
  `F Y`: one by the restriction of `b`, the other by `ψ` of the restriction of `a`. These agree
  by `hab`.
- `pullback_map_smulEnd`: inverse image `pullback ψ` sends multiplication by `a` to
  multiplication by `b`. The two maps are compared through their transposes under
  `pullbackPushforwardAdjunction ψ`. The transpose of the first is the unit composed with the
  direct image of the inverse image of multiplication by `a`. By naturality of the unit, it
  equals multiplication by `a` followed by the unit. The transpose of the second is the unit
  followed by the direct image of multiplication by `b`. By `pushforward_map_smulEnd` and
  `smulEnd_comp`, it also equals multiplication by `a` followed by the unit.
- `pullback_smulEnd_eq_zero`: if `a` annihilates a module `M`, then `b` annihilates its inverse
  image. Inverse image is a left adjoint and preserves zero morphisms.

The hypothesis `hab` has the same form as in `transportEnd_pullback_scalarEnd`
(`FreeModuleMatrixTransport`). That lemma treats the special case of the unit module.
