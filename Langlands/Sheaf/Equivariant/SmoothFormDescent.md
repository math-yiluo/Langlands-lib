# Descent of smooth differential forms

The module `Langlands.Sheaf.Equivariant.SmoothFormDescent` sets up smooth differential forms
on products `s × T`, where `s` is an open subset of a real normed space `E` and `T` is a
topological space. The forms are smooth in the first coordinate and locally constant in the
second. Such a product covers a locally symmetric space with an adelic level: `s` is a
symmetric domain and `T` is the group of finite adelic points. Its de Rham complex
computes the cohomology of the local systems on the quotient. All declarations are in the
namespace `Langlands.Sheaf.Equivariant.SmoothFormDescent`. The module supplies the form
families, the exterior derivative and the transformation laws needed to apply the sheaf
construction of `Langlands.Sheaf.Equivariant.LocalSectionDescent`.

A `q`-form with coefficients in a real normed space `F` is a function on an open set
`O ⊆ s × T` with values in the continuous alternating maps `E [⋀^Fin q]→L[ℝ] F`.

## Slices and boxes

`Space s T` is the product `s × T` as a topological space. For a function `f` on an open
set `O` of it and `t ∈ T`, `slice O f t` is the function `z ↦ f (z, t)` on `E`, extended by
zero outside the points with `(z, t) ∈ O` (`slice_apply`, `slice_restrict`, `slice_add`,
`slice_smul`). `IsBox O V W` says that `V ⊆ E` and `W ⊆ T` are open and `V × W ⊆ O`
(which forces `V ⊆ s`). `exists_box` shows that every point of `O` lies in such a box when
`s` is open. `exists_box_const` shows that a locally constant function is constant on a box
around each point.

## Smooth forms and the exterior derivative

`IsSmooth O f` holds when every point of `O` lies in a box `V × W` on which `f (z, t) = α z`
for a function `α` that is `C^∞` on `V`. Smooth forms are thus smooth in `z` and, near
each point, independent of `t`. `forms s T hs q` packages the smooth
`q`-forms on all open sets as a `LocalSubmodules (Space s T) ℂ _` family: they form complex
subspaces when `F` is a complex normed space. Smoothness passes to smaller open sets and is
a local condition (`mem_forms`).

`formDeriv O f x` is the exterior derivative `extDeriv` (Mathlib's
`Mathlib.Analysis.Calculus.DifferentialForm.Basic`) of the slice of `f` through `x`,
evaluated at the first coordinate of `x`. The module proves:

- `IsSmooth.formDeriv`: the derivative of a smooth form is smooth;
- `formDeriv_add`, `formDeriv_smul`: it is additive and complex linear on smooth forms;
  complex linearity holds because the exterior derivative commutes with the fixed
  continuous linear map `c • id` of the coefficients;
- `formDeriv_restrict`: it commutes with restriction to smaller open sets;
- `formDeriv_formDeriv`: `d ∘ d = 0` on smooth forms, from Mathlib's
  `extDeriv_extDeriv_apply`.

`derivHom hs q O` is the resulting complex linear map from smooth `q`-forms to smooth
`(q + 1)`-forms on `O` (`derivHom_apply`).

## Transformation laws

A label `k` of a type `L` acts through a map `inv k : E → E` on the first coordinate, a
complex linear map `coeff k : F →L[ℂ] F` on the coefficients, and a relation `RT k` on `T`.
`labelRel inv RT k x y` holds when the first coordinate of `x` is `inv k` of the first
coordinate of `y` and `RT k` relates the second coordinates. At a point `y`,
`transform inv coeff q k y` sends a `q`-form value `η` to
`v ↦ coeff k (η (D(inv k)(y) v₁, …, D(inv k)(y) v_q))` (`transform_apply`): the pullback of
`η` along `inv k`, followed by `coeff k`. A form `f` satisfies the law when
`f y = transform inv coeff q k y (f x)` for all labelled pairs `x`, `y`. When `inv k` acts
by `γ⁻¹` this is the invariance `γ* f = ρ(γ) f` of a form with values in a representation.

`formDeriv_transform` shows that the exterior derivative preserves the law, when each
`inv k` is `C^∞` on `s`. Near `y` the form equals `coeff k ∘ (inv k)^* α`, where `α` is the
smooth local model at `x`. The derivative is then computed by Mathlib's
`extDeriv_pullback` (naturality of `d` under smooth maps), together with the commutation of
`d` with the fixed linear map `coeff k`.

## Pullback along the second coordinate

For a continuous map `θ : T' → T` and open sets `O ⊆ s × T` and `O' ⊆ s × T'` with
`(z, θ t) ∈ O` for `(z, t) ∈ O'`, `IsSmooth.comp_prodMap` shows that composition with
`id × θ` carries smooth forms on `O` to smooth forms on `O'`. `formDeriv_comp_prodMap`
shows that it commutes with the exterior derivative. Right translation on the finite adelic
points has this form.

## Augmentation

`locallyConstant s T` is the family of locally constant `F`-valued functions on the open
sets of `s × T` (`mem_locallyConstant`). `constForm v` is the constant `0`-form with value
`v`. `augment hs O` sends a locally constant function to the corresponding `0`-form
(`augment_apply`; smoothness is `isSmooth_constForm`). `formDeriv_constForm` shows that its
exterior derivative vanishes. `transform_constForm` shows that on `0`-forms the
transformation is `coeff k` alone, so the law for constants is the law of a local system.

## Provenance

The module is an internal construction of standard objects. It describes differential forms
on `Γ \ (X × G(𝔸_f)) / K` as equivariant forms on the cover `X × G(𝔸_f)`, smooth along the
symmetric domain `X` and locally constant along the finite adelic points. This is the
description used for the de Rham complex of a locally symmetric space with coefficients in a
local system in Borel and Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition, VII.2. The analytic facts (`d ∘ d = 0`,
naturality of `d` under smooth maps) are Mathlib's.

## Checks

`lean_check` compiles the module without errors or warnings.
