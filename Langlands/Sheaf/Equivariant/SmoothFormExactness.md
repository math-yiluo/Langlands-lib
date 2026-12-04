# Exactness of the de Rham complex of descended smooth forms

The module `Langlands.Sheaf.Equivariant.SmoothFormExactness` proves that the de Rham complex
`SmoothFormComplex.formComplex` of `Langlands.Sheaf.Equivariant.SmoothFormComplex` is a
resolution of the sheaf `SmoothFormComplex.locallyConstantSheaf` of equivariant locally
constant functions. Degree zero holds for arbitrary labels and normed coefficients. Positive
degrees are proved for a complex Banach coefficient space `F` (`CompleteSpace F`, with the real
normed structure compatible with the complex one) and for labels coming from a group action with
*free slices*. Locally on the base, the cover is then a union of translates of a product `B × S`
with `B` convex. Elements that move a point of the product to another point of it act trivially
on `B` and on the coefficients. Any two points of the product with the same first coordinate lie
in one orbit (the vertical condition). All declarations are in the namespace
`Langlands.Sheaf.Equivariant.SmoothFormExactness`.

## Analytic input

- `exists_primitive`: a smooth closed form of positive degree on an open convex set `B` of a
  real normed space, with values in a complete space, has a smooth primitive on `B`. If `B` is
  nonempty, translate a point `b ∈ B` to the origin and apply
  `Langlands.Analysis.exists_primitive_of_convex` (the Poincaré lemma for open convex sets
  containing the origin, `Langlands.Analysis.ConvexPoincare`). Then translate the primitive back.
  The private lemma `extDeriv_comp_add_right` (the exterior derivative commutes with translation)
  is Mathlib's `extDeriv_pullback` for `x ↦ x + b`.
- `isLocallyConstant_of_formDeriv_eq_zero`: a smooth `0`-form on an open subset of `s × T`
  whose slice derivative `SmoothFormDescent.formDeriv` vanishes has locally constant values.
  Near a point the form agrees on a box `V × W` with a smooth function `a` on `V`. Writing the
  `0`-form as `constOfIsEmpty (a z)`, Mathlib's `extDeriv_constOfIsEmpty` turns the vanishing
  derivative into `fderiv a = 0` on `V`. Then `IsOpen.isOpen_inter_preimage_of_fderiv_eq_zero`
  shows that `a` is locally constant on `V`.

## Degree zero and the assembly

Here the labels `inv`, `coeff`, `RT` are arbitrary, as in `SmoothFormComplex`.

- `mono_augmentation`: the augmentation `locallyConstantSheaf ⟶ formSheaf 0` is a
  monomorphism, because a constant `0`-form determines its value.
- `exact_augmentation`: the short complex `locallyConstantSheaf ⟶ formSheaf 0 ⟶ formSheaf 1`
  is exact. A `0`-form `c` with `d c = 0` has locally constant values by
  `isLocallyConstant_of_formDeriv_eq_zero`. Its values satisfy `f y = coeff k (f x)` because the
  pullback by `inv k` does not change a `0`-form. So `c` is the image of a section of
  `locallyConstantSheaf` over the same open set. Exactness is checked with the local criterion
  `Langlands.Sheaf.TopologicalLocalExactness.exact_iff_locally`.
- `quasiIso_resolution_of_exact`: if the short complexes
  `formSheaf q ⟶ formSheaf (q + 1) ⟶ formSheaf (q + 2)` are exact for all `q`, then
  `SmoothFormComplex.resolution` is a quasi-isomorphism. Degree zero uses
  `exact_augmentation` and `mono_augmentation` (`CochainComplex.quasiIsoAt₀_iff`), and positive
  degrees use exactness at `q + 1`.

## Group actions with free slices

Let a group `Γ` act on `T` (`MulAction Γ T`, with continuous translations) and on `s` through
maps `act γ : E → E`. `IsSmoothAction s act` says that each `act γ` maps `s` to `s` and is
`C^∞` on `s`, that `act 1` is the identity on `s`, and that `act (γ * γ') = act γ ∘ act γ'` on
`s`. The coefficient space `F` is a complex normed space whose real structure is the restriction
of the complex one (`IsScalarTower ℝ ℂ F`), and a representation `ρ : Γ →* (F →L[ℂ] F)` gives
the coefficients. The primitive and positive-degree results below also assume that `F` is
complete. The labels are the group elements, with

- `actInv act γ = act γ⁻¹`, `actCoeff ρ γ = ρ γ` and `actRT Γ T γ t t'` meaning `t' = γ • t`;
- `actRel act γ x y = SmoothFormDescent.labelRel (actInv act) (actRT Γ T) γ x y`, which says
  that `y = γ • x` for the diagonal action on `s × T`.

So a form `f` satisfies the transformation law of `SmoothFormComplex.formSheaf` exactly when
`f (γ • x) = ρ γ ∘ (act γ⁻¹)^* (f x)`, the invariance condition for forms on the cover of
Borel and Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, second edition, VII.1.5. The lemmas `actRel_one`, `actRel_mul` and `actRel_inv` say
that these relations form the graph of an action. `transform_one`, `transform_mul` and
`transform_eq_self` are the corresponding identities for `SmoothFormDescent.transform`. The last
says that an element acting trivially on the coefficients and on an open set acts trivially on
forms at the points of that set.

`IsFreeSlice act ρ O B S` (for an open `O ⊆ s × T`, `B ⊆ E` and `S ⊆ T`) consists of:

- `isOpen_left`, `convex_left`, `subset_left`, `isOpen_right`: `B` is open, convex and
  contained in `s`, and `S` is open;
- `mem` and `cover`: `O` is the union of the translates `γ • (B × S)`;
- `free`: if `γ` carries a point of `B × S` to a point of `B × S`, then `ρ γ = 1` and `act γ`
  is the identity on `B`;
- `vertical`: two points of `s × T` with the same first coordinate in `B` and second
  coordinates in `S` are related by some element of `Γ`.

`exists_primitive_of_isFreeSlice`: let `F` be complete. On an open set `O` with a free slice,
every equivariant closed form `c` of positive degree is `formDeriv` of an equivariant smooth form
`g`. The proof
takes a point `t₀ ∈ S` and a primitive `η` on `B` of the slice `c(·, t₀)` (by
`exists_primitive`). It then proceeds in five steps:

1. On `B × S`, `c` equals `c(·, t₀)`. A vertical element relates the two points, and it acts
   trivially by `free`.
2. Write each point `x ∈ O` as `x = γ • σ` with `σ ∈ B × S` (by `cover`, chosen once). Set
   `g x = ρ γ ∘ (act γ⁻¹)^* η(σ)`. By `free`, any other such presentation gives the same value.
3. Therefore `g` satisfies the transformation law.
4. Near `x = γ • σ`, `g` is given on the box `(s ∩ act γ⁻¹ ⁻¹' B) × γ S` by the smooth function
   `z ↦ ρ γ ∘ (act γ⁻¹)^* η(act γ⁻¹ z)`, so `g` is smooth.
5. On `B × S`, the slice derivative of `g` is `d η`, which is `c(·, t₀)`. At other points,
   `SmoothFormDescent.formDeriv_transform` and the transformation laws of `g` and `c` reduce
   the equality to a point of `B × S`.

`HasFreeSlices act ρ p` says that every point of `Y` has arbitrarily small open neighbourhoods
`W` such that `p⁻¹ W` has a free slice. Under this hypothesis, for a complete coefficient space
`F` and a cover `p` whose fibres contain the orbits (`hr`):

- `exact_formDifferential`: the de Rham complex is exact in every positive degree. A closed
  section over `V` is, near each point, the derivative of the primitive given by
  `exists_primitive_of_isFreeSlice` on a smaller neighbourhood `W`
  (`TopologicalLocalExactness.exact_iff_locally`).
- `quasiIso_resolution`: `SmoothFormComplex.resolution`, the augmentation from
  `locallyConstantSheaf` placed in degree zero, is a quasi-isomorphism.

The module does not identify `locallyConstantSheaf` with the local system attached to `ρ` on a
quotient, and it does not prove that the sheaves of forms are acyclic.

## Provenance

The module is an internal construction. For a free, properly discontinuous action on a
finite-dimensional manifold with finite-dimensional coefficients, Borel and Wallach VII.2.2
(printed pp. 139–140) identify forms on the quotient with invariant forms on the cover and invoke
the de Rham comparison. The free-slice argument here supplies the local step of such a
comparison: exactness of the augmented sheaf complex of invariant forms. It does not by itself
give a manifold structure on the quotient or the acyclicity of the sheaves of forms.

For a locally symmetric space `G(ℚ) \ (X × G(𝔸_f)) / K`, one can take `s` a bounded symmetric
domain realized as an open subset of a real vector space and `T = G(𝔸_f)`. The labels then come
from `G(ℚ) × K` acting by `(γ, k) · (x, g) = (γ x, γ g k⁻¹)`, and the coefficient representation
is `ρ (γ, k) = ρ₀ γ` for a representation `ρ₀` of `G(ℚ)`, so the right factor `K` acts trivially
on the coefficients. This matters: every `(1, k)` carries a point of `B × gK` to a point of
`B × gK`, so the `free` condition forces `ρ (1, k) = 1`. With this choice, an element `(γ, k)`
relating two points of `B × gK` has `γ` in `Γ_g = G(ℚ) ∩ g K g⁻¹`. Products `B × gK` of a small
convex `B` and a coset `gK` are then free slices when `Γ_g` acts properly discontinuously on `X`
and each element of `Γ_g` with a fixed point in `X` fixes `X` pointwise and satisfies
`ρ₀ γ = 1`. The vertical condition holds because `(1, k⁻¹)` carries `(x, t)` to `(x, t k)`. The
local input is the Poincaré lemma on convex sets. The descent of the primitive is the standard
argument that a closed form on a quotient by a free action is locally exact.

## Checks

`lean_check` compiles the module without errors or warnings.
