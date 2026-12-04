# Descent of equivariant sections satisfying a local condition

The module `Langlands.Sheaf.Equivariant.LocalSectionDescent` builds sheaves of modules on a
base space `Y` from functions on a covering space `X` that satisfy a local condition and a
prescribed transformation law. Sheaves of differential forms on a quotient, written as
equivariant forms on a cover, have this shape. All declarations are in the namespace
`Langlands.Sheaf.Equivariant.LocalSectionDescent`. Spaces are `TopCat.{0}`, `R` is a
commutative ring and `M` an `R`-module.

## The local condition

`LocalSubmodules X R M` assigns to each open set `O` of `X` a submodule `carrier O` of the
functions `O → M`. Two conditions are required:

- `restrict`: the restriction of an admissible function to a smaller open set is admissible;
- `isLocal`: a function on `O` is admissible as soon as every point of `O` has an open
  neighbourhood in `O` on which its restriction is admissible.

Locally constant functions, smooth functions and smooth differential forms on open subsets of
a manifold are examples.

## Sections and the sheaf

Fix a continuous map `p : X ⟶ Y`, a relation `r : L → X → X → Prop` labelled by a type `L`,
and linear maps `a k x y : M →ₗ[R] M`. For an open set `V` of `Y`, `sections p S r a V` is
the submodule of admissible functions `f` on the inverse image `p⁻¹ V` such that
`f y = a k x y (f x)` whenever `r k x y`. The transformation may depend on the points, as it
does for the action of a group on forms through the derivative of its action on the base.
`restrict` is restriction of functions, and `presheaf p S r a` is the resulting presheaf of
`R`-modules on `Y`.

`isSheaf` proves the sheaf condition when every labelled pair lies in one fibre
(`r k x y → p x = p y`). Given compatible sections on a cover `U i` of an open set, the glued
function takes at `x` the value of the section of some `U i` containing `p x`. Compatibility
makes this independent of the choice. It is admissible by `isLocal`, since near each point it
agrees with one of the given sections. It satisfies the transformation law, because both
points of a labelled pair lie over the same point of `Y` and so can be read in one section.
`sheaf` is the resulting sheaf. The argument is the same as for locally constant functions,
with `isLocal` in place of local constancy.

## Morphisms

`presheafHom` builds a morphism between two such presheaves, with admissible functions `S` and
`S'` and laws `a` and `a'` for the same relation, from linear operators
`D O : S.carrier O →ₗ[R] S'.carrier O` on the open sets of `X`. It needs `D` to commute with
restriction (`hres`) and to carry sections satisfying the law `a` to functions satisfying `a'`
(`hequiv`). An exterior derivative of forms is such an operator.

`pullbackHom` treats a commutative square `t ≫ p = p' ≫ s` of continuous maps, with `p'` a
second cover. Precomposition with `t` sends sections over `V` to sections over the inverse
image of `V` under `s`. This gives a morphism from `presheaf p S r a` to the direct image along
`s` of `presheaf p' S' r' a'`. It needs admissible functions to pull back to admissible
functions (`hS`). It also needs every labelled pair `r' k' x y` upstairs to map to a labelled
pair `r k (t x) (t y)` with `a' k' x y = a k (t x) (t y)` (`hr`).

## Provenance

The module is an internal construction. It generalizes the descent of locally constant
coefficient functions, in which the admissible functions are the locally constant ones, to an
arbitrary local condition and to point-dependent transformation laws. It asserts no external
theorem. Mathematically it is the description of a sheaf on a quotient by its equivariant
sections on the cover, as used for associated coefficient systems and invariant differential
forms in Borel and Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
Reductive Groups*, second edition, VII.2.

## Checks

`lean_check` compiles the module without errors or warnings.
