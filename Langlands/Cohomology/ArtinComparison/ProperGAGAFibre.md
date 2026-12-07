# Fibres of the algebraization

For an algebraic atlas `G` of a finite locally free analytic algebra `A` on
the complex points of a smooth proper complex scheme `R`, this module
compares the fibres of `G.algebraization` at complex points with the
analytic fibres `analyticAlgebraFibre s r` of `A`. It does this after base
change to any open subscheme `j : X ⟶ R`. The main constructions are
`AlgebraicAlgebraAtlas.squareFibreEquiv` and `squareFibreEquiv_tmul`, which
supply the fields `fibreEquiv` and `fibreEquiv_tmul` of
`FiniteGAGAComparison`.

## Linear algebra

- `bijective_of_span_of_basis`: a linear map is bijective if it sends a
  spanning family to a basis.
- `fibre_basis_of_basis`: let `b` be a basis of an `O`-algebra `M`, and let
  `ev : O → ℂ` have a section `c`. Then the classes of `b` form a complex
  basis of the fibre `M ⧸ (ker ev) M`.
- `linearIndependent_span_smul`: rescaling a basis by a single nonzero scalar
  gives a basis.
- `tmul_algebraMap_mul`: in `ℂ ⊗_S T`, an element of `S` acting on `T` can
  be moved to the left factor.

## Stalks and fibres of an analytic algebra with a frame

- `IsAnalyticAlgebraFrame.stalk_basis`: the germs at `r` of a frame of `A`
  form a basis of the stalk of `A` over the stalk of holomorphic functions.
  A germ is represented on a smaller open, where it has coordinates in the
  frame. Coordinates of germs are unique because coordinates on every
  smaller open are unique.
- `IsAnalyticAlgebraFrame.fibre_basis`: hence their classes form a complex
  basis of `analyticAlgebraFibre s r`. This combines `fibre_basis_of_basis`
  with evaluation at `r`, which has the constants as a section.
- `analyticAlgebraFibre_mk_germ_scalar`: the class in the fibre at `r` of
  the germ of `s(f)` is the scalar `f(r)`.
- `complexLocalValue_ne_zero_of_mem_basicOpen`: a regular function does not
  vanish at the complex points of its basic open.

## A fibre frame on the base

- `algebraizationHom_app_sectionsIso_hom`: on sections over an affine open,
  the structure map of the algebraization is `affineScalar`, through
  `sectionsIso`.
- `exists_fibre_frame`: let `W` be an affine open containing the complex
  point `r`. Then there are a regular function `g` on `W` with `g(r) ≠ 0` and
  algebraic sections `e_k` over `W`, with two properties. The classes of their
  germs form a complex basis of the analytic fibre at `r`. And for every
  algebraic section `σ` over `W`, some `s(g)^M σ` is a regular combination
  of the `e_k`.

  The proof chooses an open `opens a` of the atlas containing `r` and a basic
  open `D(g) ⊆ W ⊓ opens a` containing `r`. By `exists_pow_mul_eq_restrict`,
  the frame `frame a` on `D(g)` times a power of `g` extends to algebraic
  sections over `W`. After a common power of `g` these are the `e_k`. On
  `D(g)` they are the frame times a unit, so `fibre_basis` and
  `linearIndependent_span_smul` give the basis. For `σ`, the coordinates of
  its restriction to `D(g)` get numerators by `exists_numerators`. The
  difference vanishes on `D(g)` and is killed by a power of `g`
  (`exists_pow_scalar_mul_eq_zero`).

## The comparison over an open subscheme

Let `j : X ⟶ R` be an open immersion of complex schemes and
`h : IsPullback q.left i j.left G.algebraizationHom` a pullback square.

- `squareSectionsIso h hU`: for an affine open `U` of `X`, the sections of
  `Y` over `q⁻¹ U` are the algebraic sections over the image `j U`.
  `squareSectionMap_eq` identifies `squareSectionMap h U` with this
  isomorphism followed by the inclusion. So `squareSectionMap h U` is
  injective (`squareSectionMap_injective`), and its image is exactly the
  algebraic sections (`isAlgebraicSection_squareSectionMap`,
  `exists_squareSectionMap_eq`).
- `squareSectionMap_scalar`: a regular function `z` on `j U` acts on the
  sections of `Y` as multiplication by `s(z^an)`.
- `complexSectionEvaluate_appIso`: evaluating a regular function on `j U` at
  the image of a complex point `x` of `U` is the same as evaluating its
  pullback at `x`.
- `squareFibre_commutes`: the map `b ↦ [germ of squareSectionMap h U b]` is
  linear over `Γ(X.left, U)`, where `Γ(X.left, U)` acts on the analytic
  fibre through evaluation at `x`.
- `squareFibre_bijective`: every complex-linear map from
  `ℂ ⊗[Γ(X.left, U)] Γ(Y.left, q⁻¹ U)` to the analytic fibre at `j x` that
  sends `1 ⊗ b` to the class of the germ of `squareSectionMap h U b` is
  bijective. Take `g` and `e_k` from `exists_fibre_frame` for `W = j U`, and
  let `b_k` be the sections of `Y` corresponding to the `e_k`. The images of
  the `1 ⊗ b_k` form a basis. The `1 ⊗ b_k` span: for every `b`,
  `g^M b = ∑ h_k b_k` with `g(x) ≠ 0`, so
  `1 ⊗ b = g(x)^{-M} ∑ h_k(x) (1 ⊗ b_k)`.
  `bijective_of_span_of_basis` concludes.
- `squareFibreEquiv h U hU x` is the resulting isomorphism of complex
  algebras. It is lifted from the algebra map `b ↦ [germ]` by
  `AlgHom.liftEquiv`. `squareFibreEquiv_tmul` computes it on `1 ⊗ b`.

## Sources

This is the comparison of fibres underlying SGA 1, Exposé XII,
Théorème 4.4 and Corollaire 4.6: for the algebraic sheaf of algebras `F`
with `F^an = A`, the fibre `F(x) = F_x ⊗ ℂ` is the analytic fibre
`A_x ⊗ ℂ`, because `F^an_x = F_x ⊗_{O_x} O^an_x` and both are free of the
same rank. The proof here uses explicit frames instead of the flatness of
`O^an_x` over `O_x`.
