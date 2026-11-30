# Vector bilinear coordinate groups

Lean module: `Langlands.GroupScheme.VectorBilinearCoordinateGroup`, namespace
`Langlands.GroupScheme.VectorBilinearCoordinate`.

For a commutative ring `R`, finite index types `ι`, `κ` and coefficients `c : ι → ι → κ → R`,
the pairs `(a, b) ∈ Aⁱ × Aᵏ` over a commutative `R`-algebra `A` form a group under

`(a, b) · (a', b') = (a + a', b + b' + β(a, a'))`, with `β(a, a')ₖ = ∑ᵢⱼ cᵢⱼₖ aᵢ a'ⱼ`.

The module builds the affine group scheme over `Spec R` with these points. It is
corepresented by the polynomial ring `R[xᵢ, yₖ]`, and it is smooth, affine, flat and locally
of finite type over `Spec R`. It generalizes `BilinearCoordinate.groupScheme` (module
`BilinearCoordinateGroup`), whose central coordinate is one-dimensional.

These groups serve as coordinate models of unipotent groups with a central vector subgroup
(the points `(0, b)`), a vector quotient (the vector coordinate `a`), and a bilinear cocycle
`β` in the group law. By a direct computation from the group law, the commutator of `(a, b)`
and `(a', b')` is `(0, β(a, a') − β(a', a))`, the alternating difference of the cocycle. The
examples in the Library are the root groups `U_a` of multipliable relative roots `a`: the
doubled root group `U_{2a}` is the central vector subgroup used for the chart, and
`U_a/U_{2a}` is the vector quotient (Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*
(2023), §2.6.8, and Borel–Tits, *Groupes réductifs* (1965), Theorem 3.17). The construction is
internal to the Library.

## The group of coordinates

- `form c a a'`: the vector-valued bilinear form `β`. It is additive in each argument
  (`form_add_left`, `form_add_right`), sends a negated first argument to the negation
  (`form_neg_left`), and vanishes when either argument is zero (`form_zero_left`,
  `form_zero_right`).
- `Coordinates c`: the points `(vec, center)`. Its `Group` instance has unit `(0, 0)`, the
  product above, and inverse `(a, b)⁻¹ = (-a, -b + β(a, a))`. The `@[simp]` lemmas
  `vec_one`, `center_one`, `vec_mul`, `center_mul`, `vec_inv` and `center_inv` give the
  coordinates of these.
- `Coordinates.map f hf`: a ring map `f` carrying the coefficients `c` to `d` induces a group
  homomorphism `Coordinates c →* Coordinates d`, applied to both coordinates (`vec_map`,
  `center_map`).

## The functor and the group scheme

- `algebraCoefficients R c A`: the coefficients pushed to an `R`-algebra `A`.
- `functor R c : CommAlgCat R ⥤ GrpCat`, with `A ↦ Coordinates (algebraCoefficients R c A)`
  (`functor_map_vec`, `functor_map_center`).
- `coordinateAlgebra R ι κ`: the polynomial ring `R[xᵢ, yₖ]`, the variable `Sum.inl i` being
  `xᵢ` and `Sum.inr k` being `yₖ`. `valuation a b` is the valuation of the variables at the
  point `(a, b)`. `corepresentableBy R c` says that this ring corepresents the functor
  (`corepresentableBy_homEquiv`).
- `groupScheme R c : GroupScheme (Spec R)`: the group scheme obtained from the
  corepresentation.
- `pointsEquiv R c T`: the points over a test scheme `T` over `Spec R` are the coordinates with
  values in `Γ(T)`, multiplicatively. The identification is natural in `T`
  (`pointsEquiv_naturality`, `vec_pointsEquiv_comp`, `center_pointsEquiv_comp`), and points are
  determined by their coordinates (`points_ext`).
- `isAffineHom`, `smooth` (also as an instance), `flat` and `locallyOfFiniteType`: the
  structure morphism is affine, smooth, flat and locally of finite type, since it is the
  structure morphism of the affine space `Spec R[xᵢ, yₖ]` (`groupScheme_hom`).

## Proofs

The group axioms are identities of polynomials in the coordinates, which follow from the
bilinearity of `form`. The functor is corepresented by the polynomial ring through the
universal property of `MvPolynomial`. Smoothness, flatness and finite type come from the
corresponding properties of the polynomial algebra over `R`.
