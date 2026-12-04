# The de Rham complex of descended smooth forms

The module `Langlands.Sheaf.Equivariant.SmoothFormComplex` assembles the smooth forms of
`Langlands.Sheaf.Equivariant.SmoothFormDescent` into a cochain complex of sheaves of complex
vector spaces on a base space `Y`. It does so by the descent construction of
`Langlands.Sheaf.Equivariant.LocalSectionDescent`. The complex comes with an augmentation
from the sheaf of equivariant locally constant functions on preimages, and pullback along maps
of covers of the form `id × θ`. All declarations are in the namespace
`Langlands.Sheaf.Equivariant.SmoothFormComplex`.

## Setting

`s` is an open subset of a real normed space `E` (`hs : IsOpen s`), `T` is a topological
space and `F` is a complex normed space. A continuous map `p : s × T ⟶ Y` is the cover. Labels
`k` of a type `L` act through `inv k : E → E`, `coeff k : F →L[ℂ] F` and a relation `RT k`
on `T`, as in `SmoothFormDescent.labelRel` and `SmoothFormDescent.transform`. The hypothesis
`hr` says that labelled pairs lie in one fibre of `p`. `hinv` says that each `inv k` is
`C^∞` on `s`.

For a locally symmetric space `Γ \ (X × G(𝔸_f)) / K` one takes `s × T = X × G(𝔸_f)`. The
labels are pairs `(γ, k)`, with `inv (γ, k)` the action of `γ⁻¹` on `X`,
`RT (γ, k) g g'` meaning `g' = γ g k`, and `coeff (γ, k) = ρ(γ)`.

## The complex

- `formSheaf hs p inv coeff RT hr q` is the descended sheaf of smooth `q`-forms. Its
  sections over an open `V ⊆ Y` are the smooth `q`-forms `f` on `p⁻¹ V` with
  `f y = coeff k ∘ (inv k)^* (f x)` for labelled pairs (`formSheaf_obj`).
- `locallyConstantSheaf p inv coeff RT hr` is the descended sheaf of locally constant
  `F`-valued functions with `f y = coeff k (f x)`: its sections over `V` are the locally
  constant functions on `p⁻¹ V` with this law.

  Under the present hypotheses this sheaf need not be locally constant on `Y`. For example,
  let `ℤ/2` act on `ℝ` by `x ↦ -x`, with `p x = |x|` onto `[0, ∞)`, and on the coefficients
  `ℂ` by the sign. Its sections near `0` are odd locally constant functions on a symmetric
  interval, hence zero, while near a positive point they are arbitrary. So the stalk at `0` is
  zero and the stalks at positive points are `ℂ`. Identifying `locallyConstantSheaf` with the
  local system of a representation requires a geometric specialization with local
  trivializations, for example a free and properly discontinuous action, as in Borel and
  Wallach VII.2.2.
- `formDifferential` is the exterior derivative `formSheaf q ⟶ formSheaf (q + 1)`, the
  `presheafHom` of `SmoothFormDescent.derivHom`. It commutes with restriction by
  `formDeriv_restrict` and preserves the transformation law by `formDeriv_transform`.
  `formDifferential_comp` is `d ∘ d = 0`, from `formDeriv_formDeriv`.
- `formComplex` is the resulting cochain complex indexed by `ℕ` (`formComplex_X`,
  `formComplex_d`).
- `augmentation` includes `locallyConstantSheaf` into the `0`-forms as constant forms, and
  `augmentation_comp` shows that the exterior derivative kills it. `resolution` is the
  resulting cochain map from `locallyConstantSheaf` placed in degree zero to `formComplex`
  (`resolution_f_zero`).

The module does not prove that `resolution` is a quasi-isomorphism. Exactness of the augmented
complex on `Y` needs a local exactness argument for the descended sections. The Poincaré lemma
on `s` supplies the local input for forms upstairs, but by itself it does not give exactness of
the descended complex: with `s` the punctured plane, `T` a point, trivial labels and `Y` a
point, the descended complex is the complex of all smooth forms on the punctured plane, whose
first cohomology is nonzero.

## Pullback

For a second cover `p' : s × T' ⟶ Y'` with labels `L'`, a continuous `θ : T' → T` and a
continuous `σ : Y' ⟶ Y`, write `prodMap hθ : s × T' ⟶ s × T` for `id × θ`. Assume:

- `hts`: the square `prodMap hθ ≫ p = p' ≫ σ` commutes;
- `hlab`: every relation `RT' k' t₁ t₂` maps to a relation `RT k (θ t₁) (θ t₂)` for some
  label `k` with the same `inv` and `coeff`.

Then precomposition with `id × θ` gives `formPullback`, a morphism from `formSheaf q` on `Y`
to the direct image along `σ` of `formSheaf q` on `Y'`. Smoothness is preserved by
`IsSmooth.comp_prodMap`, and the laws match because `transform` only depends on `inv`,
`coeff` and the first coordinate (`prodMap_mem` places the image in the right open set).
`locallyConstantSheafPullback` is the same for locally constant functions.
`formPullback_comp_formDifferential` shows that pullback commutes with the exterior derivative
(`formDeriv_comp_prodMap`). This gives the cochain map `formComplexPullback` into the
degreewise direct image of `formComplex` on `Y'` (`formComplexPullback_f`).
`resolution_comp_formComplexPullback` shows that it lies over `locallyConstantSheafPullback`
in degree zero. A degree-zero square over the coefficient map of this kind is what is needed to
compute pullback on sheaf cohomology through right resolutions.

For a locally symmetric space with levels `K' ⊆ a K a⁻¹`, right translation `θ g = g a` on
`G(𝔸_f)` has this form, and the label `(γ, k)` maps to `(γ, a⁻¹ k a)`.

## Provenance

The module is an internal construction. When the labels come from a free and properly
discontinuous action with a coefficient representation, it is the de Rham complex of the
corresponding local system on a locally symmetric space, written by equivariant forms on the
cover, as in Borel and Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition, VII.1.5 and VII.2.2. The generic
construction only assumes fibrewise labelled relations, under which `locallyConstantSheaf` is
the sheaf of equivariant locally constant functions on preimages. Its functoriality under right translation by the finite adelic points is
the one used for Hecke operators.

## Checks

`lean_check` compiles the module without errors or warnings.
