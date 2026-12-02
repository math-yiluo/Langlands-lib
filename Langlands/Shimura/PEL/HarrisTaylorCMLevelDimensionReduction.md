# Relative dimension of the Harris CM level schemes from tangent dimensions

This module proves that the tangent dimension statement `CMTangentDimensionStatement`
(`HarrisTaylorCMTangentDimensionStatement.lean`) implies the relative dimension statement
`CMLevelRelativeDimensionStatement` (`HarrisTaylorCMLevelDimensionStatement.lean`). It is an
internal derivation: it uses only Yoneda's lemma for the representing scheme and the general
module `FirstOrderLiftsRelativeDimension`. It does not prove either statement.

All declarations are in the namespace `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`. The
variables and named prerequisite hypotheses are those of `CMLevelRelativeDimensionStatement`,
written "…" below and taken implicitly here. `moduli` is `smallLevelClassPresheafTower …`.

## Main theorem

`cmLevelRelativeDimensionStatement_of_cmTangentDimensionStatement`:

`CMTangentDimensionStatement … → CMLevelRelativeDimensionStatement …`.

Both statements have the same hypotheses: `A` is a division algebra, and `3 ≤ n` or `E` has a
real place other than `C.distinguished`. Under them, if the tangent fibres of `(moduli).obj U`
are `Hom_κ(W, -)` with `dim W = n - 1` naturally in the coefficients, then for every
representing evidence `R : CMLevelRepresentation … U` the structure morphism
`R.base.obj.hom : S_U ⟶ Spec F` satisfies `SmoothOfRelativeDimension (n - 1)`.

## Points of the representing scheme and their first-order lifts

The following declarations are in the namespace `CMLevelRepresentation`, for a representing
evidence `R` at a level `U` and a point `p : Spec κ ⟶ S_U` with values in a field `κ : Type`.
`R.represents` is a natural isomorphism from `uliftYoneda.{1}.obj R.base`, the universe-lifted
functor of points of `R.base` on the admissible bases, to `(moduli).obj U`.

- `uliftYoneda_map_up`: restriction of points along a test morphism is composition.
- `testPoint p : specTest κ (p ≫ R.base.obj.hom) ⟶ R.base`, the point `p` as a morphism of
  admissible bases. `pointClass p` is its class in `(moduli).obj U` over `Spec κ`, the image
  under `R.represents`.
- `liftHom p g`. A first-order lift `g : Lift R.base.obj.hom p k` (in the sense of
  `FirstOrderLiftsRelativeDimension`) is a morphism `Spec (κ ⊕ κᵏ) ⟶ S_U` that restricts to
  `p` on the closed point and lies over `Spec (κ ⊕ κᵏ) → Spec κ → Spec F`. So it is a morphism
  of admissible bases `firstOrderTest κ (p ≫ R.base.obj.hom) k ⟶ R.base`. The lemmas
  `firstOrderTestPoint_comp_liftHom` and `firstOrderTestMap_comp_liftHom` show that it is
  compatible with the closed point and with the maps `firstOrderTestMap κ β φ`.
- `liftEquiv p k : Lift R.base.obj.hom p k ≃ tangentFibre … U κ (p ≫ R.base.obj.hom)
  (pointClass p) k`. It sends `g` to the class of `liftHom p g`; by naturality of
  `R.represents` this class restricts to `pointClass p`. The inverse applies `R.represents.inv`
  to a class and takes the underlying scheme morphism. Naturality of `R.represents.inv`, and
  the fact that it inverts `R.represents.hom`, show that this morphism restricts to `p`.
  `liftEquiv_map` proves that `liftEquiv` turns `Lift.map φ` into `tangentFibreMap φ`, again by
  naturality of `R.represents`.

## Proof

1. `eq_of_tangentDimension`. Let `V₀ ⊆ Spec F` and `V ⊆ S_U` be affine opens with
   `V ≤ R.base.obj.hom⁻¹ V₀`, let the image of `p` lie in `V`, and let the ring map
   `Γ(Spec F, V₀) → Γ(S_U, V)` be standard smooth of relative dimension `m`. Then `m = n - 1`.
   `CMLevelTangentDimensionStatement … U` applied to `κ`, `p ≫ R.base.obj.hom` and
   `pointClass p` gives `W` with `dim W = n - 1` and natural bijections `e k`. The composites
   `e k ∘ liftEquiv p k : Lift R.base.obj.hom p k ≃ Hom_κ(W, κᵏ)` are natural in `φ`
   (`liftEquiv_map` and the naturality of `e`). Then
   `FirstOrderLifts.relativeDimension_eq_finrank` gives `m = dim W = n - 1`.
2. The main theorem. `R.smooth` says that `R.base.obj.hom` is smooth. For every point `x` of
   `S_U`, Mathlib's `AlgebraicGeometry.Smooth.exists_isStandardSmooth` gives affine opens
   `V₀ ⊆ Spec F` and `V ∋ x` with `V ≤ R.base.obj.hom⁻¹ V₀` and a standard smooth ring map
   `Γ(Spec F, V₀) → Γ(S_U, V)`. `Langlands.AlgebraicGeometry.exists_standardSmooth_dimension`
   (`SmoothFieldRelativeDimensionDescent.lean`) gives its relative dimension `m`. Step 1,
   applied to the point `S_U.fromSpecResidueField x : Spec κ(x) ⟶ S_U`, whose image is
   `{x} ⊆ V`, gives `m = n - 1`. These charts witness `SmoothOfRelativeDimension (n - 1)`.

The tangent dimension statement is used at the residue fields of all points of `S_U`,
including non-closed ones. This is why `CMTangentDimensionStatement` quantifies over all
fields over `F`.
