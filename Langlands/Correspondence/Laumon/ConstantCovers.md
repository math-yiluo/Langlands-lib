# Covers of `𝔾_m` pulled back from the ground field

Module `Langlands.Correspondence.Laumon.ConstantCovers`, namespace `Langlands.Henniart.Laumon`.
The main result is `coverKernel_specialCover_le_gmGeometricSubgroup`. For a finite field `k`, the
kernel of the quotient of `π₁(𝔾_m)` classifying the special covers (`specialCover`, Katz 1986,
(1.3.1)) is contained in the geometric fundamental group `gmGeometricSubgroup`, the kernel of
`π₁(𝔾_m) → π₁(Spec k)`. The reason is that the pullbacks to `𝔾_m` of the finite étale
`k`-schemes are special.

## Points

`specMap_comp_eq_of_isFinite`: let `X` be finite over `Spec R`, and let `z : Spec M ⟶ X` lie
over `Spec φ` for `φ : R → M`. Then `z` is unchanged by precomposition with `Spec τ`, for any
ring endomorphism `τ` of `M` fixing the elements integral over `R` (through `φ`). The scheme `X`
is affine. Its global sections are finite over `R` (Mathlib's `Scheme.Hom.finite_appTop`), so
their images in `M` are integral over `R`.

## Fibres of base changes

For `f : X ⟶ Y` and a geometric point `t` of `X`:

- `pullbackPathHom_eq_one_of_smul_eq`: an element of `π₁(X, t)` acting trivially on the fibres of
  all base changes along `f` has trivial image under `pullbackPathHom f t`;
- `smul_eq_of_pullbackPathHom_eq_one`: conversely, an element with trivial image acts trivially
  on these fibres.

Both follow from weil-conjectures's `pullbackFiberIso`.

## Points over a field

Let `c : k → K` be a map of fields with `k` perfect and `Ω` a separable closure of `K`.

- `fieldGaloisLift_eq_of_isIntegralElem`: let `σ ∈ Gal(Ω/K)` fix the elements of `Ω` integral
  over `k`. Then its extension `fieldGaloisLift K Ω σ` to `Ω̄` fixes the elements of `Ω̄`
  integral over `k`. Such an element is separable over `k` because `k` is perfect. Its minimal
  polynomial over the separably closed `Ω` is therefore separable of degree one, so it lies in
  `Ω`.
- `specMap_comp_eq_of_pullback`: let `f : Spec K ⟶ Y` and `g : Y ⟶ Spec k` compose to `Spec c`.
  Then every geometric point of `P ×_k Y` over `fieldGeometricPoint K Ω ≫ f`, for a finite étale
  `k`-scheme `P`, is fixed by `Spec` of such an extension. Its component in `P` is fixed by
  `specMap_comp_eq_of_isFinite`, and its component in `Spec K` is fixed because the extension is
  `K`-linear.

## Constant covers are special

- `isTameCoverAt_pullback_gmStructure`: the pullback to `𝔾_m` of a finite étale `k`-scheme is
  tame at every end. The local monodromy acts on its fibre at `gmEndPoint k e` through
  `fieldGaloisToAut` (`pullbackPathIso_hom_app_left`, `fieldGaloisToAut_hom_app_left`). The wild
  inertia `endWildInertia k` fixes `endTameField k`, which contains the constants
  `endConstants k`, the elements of `endGenericClosure k` algebraic over `k`.
- `specialCover_pullback_gmStructure`: the pullback is special relative to every end. It is tame
  at the opposite end, and its geometric monodromy group is trivial by
  `smul_eq_of_pullbackPathHom_eq_one`, so it has a single Sylow `p`-subgroup.
- `coverKernel_specialCover_le_gmGeometricSubgroup` combines these with
  `pullbackPathHom_eq_one_of_smul_eq`.

All declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.
