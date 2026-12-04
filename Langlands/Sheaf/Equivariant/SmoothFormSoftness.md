# Softness of the sheaves of descended smooth forms

The module `Langlands.Sheaf.Equivariant.SmoothFormSoftness` proves that the sheaves of
descended smooth forms `SmoothFormComplex.formSheaf` are `c`-soft in the sense of
`Langlands.Sheaf.CompactSoft.IsCSoft`, provided the base is Hausdorff and the cover carries
invariant smooth cutoff functions. All declarations are in the namespace
`Langlands.Sheaf.Equivariant.SmoothFormSoftness`.

The module imports `Langlands.Sheaf.Equivariant.SmoothFormComplex` (the sheaves `formSheaf`)
and `Langlands.Sheaf.CompactSoft` (`IsCSoft`, `isCSoft_iff`, the germs `setGerm` along a subset,
`exists_setGerm_eq` and `setGerm_ext`). From `Langlands.Sheaf.CompactSupport` it uses
`support` and `isClosed_support`.

## Setting

As in `SmoothFormComplex`: `s` is an open subset of a real normed space `E` (`hs : IsOpen s`),
`T` is a topological space, `F` is a complex normed space, and `p : s × T ⟶ Y` is a continuous
map to a topological space `Y`. Labels `k : L` act through `inv k : E → E`,
`coeff k : F →L[ℂ] F` and a relation `RT k` on `T`; `SmoothFormDescent.labelRel inv RT k x y`
says that `y` is the image of `x` under the label `k`. The hypothesis `hr` says that labelled
pairs lie in one fibre of `p`.

## Smooth functions on the cover

- `IsSmoothFun χ`, for `χ : s × T → ℝ`, says that near every point `χ` is a `C^∞` function of
  the first coordinate alone: every point `(z, t)` has open sets `V ∋ z` in `E` and `W ∋ t` in
  `T` and a function `α : E → ℝ`, `C^∞` on `V`, with `χ (y, u) = α y` for `y ∈ V ∩ s` and
  `u ∈ W`. This is the scalar analogue of `SmoothFormDescent.IsSmooth`.
- `IsSmooth.smul`: if `χ` satisfies `IsSmoothFun` and `f` is a smooth `q`-form on an open
  subset of `s × T` (`SmoothFormDescent.IsSmooth`), then so is `χ • f`. On the intersection of
  the two product neighbourhoods the slice of `χ • f` is `β • α`, which is `C^∞` as a product of
  `C^∞` functions.

## Invariant cutoffs

`HasInvariantCutoffs p inv RT` says: for every compact set `K` and open set `U` of `Y` with
`K ⊆ U` there are a function `χ : s × T → ℝ`, an open set `W` of `Y` and a compact set `C` of
`Y` with `K ⊆ W` and `C ⊆ U`, such that

- `χ` satisfies `IsSmoothFun`;
- `χ y = χ x` for every labelled pair `(x, y)`;
- `χ x = 1` whenever `p x ∈ W`;
- `χ x = 0` whenever `p x ∉ C`.

For a locally symmetric space with cover `X × G(𝔸_f)` such functions are obtained from a
partition of unity on `X` averaged over the arithmetic group; this module only uses them as a
hypothesis.

## `c`-softness

`isCSoft_formSheaf hs p inv coeff RT hr hcut q`: if `Y` is Hausdorff and `hcut` provides
invariant cutoffs, then `formSheaf hs p inv coeff RT hr q` is `c`-soft, for every degree `q`.

The proof follows the criterion `CompactSoft.isCSoft_iff`. A germ along a compact `K` is
represented by a section `f` over an open `U ⊇ K` (`exists_setGerm_eq`). Take a cutoff `χ` for
`K ⊆ U`, with `W` and `C`, and let `g` be `χ • f` on `p⁻¹ U` and `0` off `p⁻¹ U`.

- `g` is smooth: on `p⁻¹ U` by `IsSmooth.smul`; at a point off `p⁻¹ U` the point lies over the
  open set `Y \ C` (which is open because `C` is compact in a Hausdorff space), where `g`
  vanishes on a product neighbourhood.
- `g` satisfies the transformation law of `formSheaf`: labelled pairs lie in one fibre of `p`,
  so both points are over `U` or both are not; over `U` this uses the invariance of `χ`, the
  `ℝ`-linearity of `SmoothFormDescent.transform` and the law for `f`.
- The support of the global section `g` is contained in `C`, because `g` restricts to zero on
  `Y \ C`; it is closed (`CompactSupport.isClosed_support`), hence compact.
- On `W ∩ U`, which contains `K`, the cutoff is `1`, so `g` and `f` have the same restriction,
  and therefore the same germ along `K` (`setGerm_ext`).

This is the standard argument that a sheaf of modules over a sheaf of rings admitting smooth
cutoff functions is soft, carried out for sections defined on the cover; the invariance of the
cutoffs is what makes the product `χ • f` satisfy the descent law.
