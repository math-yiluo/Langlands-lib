# Integral automorphisms inverting a split torus and their generic fibres

Module `Langlands.GroupScheme.IntegralModel.IntegralTorusInversion`.

## Declarations

- `Langlands.GroupScheme.splitTorus.eq_neg_of_pointsEquiv`: an endomorphism `τ` of a coordinate
  split torus `splitTorus S I` such that, on every point `x` and for every exponent `m`,
  `∏ⱼ (τ x)ⱼ^{mⱼ} = ∏ⱼ xⱼ^{-mⱼ}`, is the inversion `CommGroupScheme.groupHom (-𝟙 _)`. The proof
  compares points (`hom_ext_points`), computes the inversion on points with
  `comp_groupHom_zsmul`, and evaluates the hypothesis at the exponents `Pi.single j 1`.

In namespace `Langlands.GroupScheme.IntegralModel`, for an integral model `N` over a domain `A`
with fraction field `L` and an automorphism `φ` of `N.group`:

- `N.genericAut φ`: the automorphism of the generic group obtained by base change of `φ` and the
  generic identification. `N.isoOfAut φ` is `φ` as a model isomorphism
  `N.Iso N (N.genericAut φ)`, and `N.homOfAut φ` the corresponding model homomorphism.
- `genericSplitTorusHom_comp_genericAut`: if `φ` restricts to inversion on a coordinate split
  torus `i` (`i ≫ φ.hom = groupHom (-𝟙) ≫ i`), then the generic automorphism restricts to
  inversion on the generic fibre `N.genericSplitTorusHom i`. Base change preserves negatives of
  homomorphisms of commutative group schemes (`CommGroupScheme.baseChange_additive`) and
  inversion commutes with the isomorphism `splitTorus.baseChangeIso`.
- `genericAut_targetMapLinear_lieMap`: the differential of `N.genericAut φ` on the image of an
  integral Lie vector `Z` is the image of the differential of `φ` on `Z`
  (`IntegralModel.Hom.lieMap_naturality` for `N.homOfAut φ`).
- `algebraMap_smul_equiv_lieMap` and `equiv_lieMap_smulOfUnit_trans`: integral scalars act on the
  generic Lie algebra through `A → L`; rescaling a trivialization of an integral submodule by a
  unit rescales the image of its value at `1` by the same unit.

These are derived results; they add no axiom.
