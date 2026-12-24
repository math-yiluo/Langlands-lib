# Disc maps from integral squares

Module `Langlands.Ngo.Hitchin.CameralDiscSquare`.

On a completed disc `Spec Ω[[t]]` over a field `Ω`, `IsCameralDiscMap α f`
(module `Langlands.Ngo.Hitchin.CameralPicardDefect`) asks that a map `f : G ⟶ H` of
smooth affine commutative group schemes is the morphism induced by the generic
normalized comparison: for a comparison `g` from the points of `G` to the fixed Weil
group of the cameral cover `Local.cameralAlgebra α` and an identification `d` of the
points of `H` with the fixed Weil group of its normalization,

`groupHom f = AffinePointComparison.map (normalizedComparison Ω((t)) (Local.cameralAction α) (Local.characterAction P) g d)`.

This is the comparison of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§4.8 (the map from the regular centralizer to its finite type Néron model `J♭`,
restricted to a completed disc and compared with the local normalized map). This
module reduces that identity to a commuting square of integral points, which can be
checked on points.

## Contents

- `FixedWeil.coverMap_app_apply`: the change of cover `FixedWeil.coverMap ρ σ τ f hf`
  sends a character `χ` to the character whose value at `x` is
  `Algebra.TensorProduct.map f (AlgHom.id R A) (χ x)`. The proof is `rfl`.
- `AffinePointComparison.map_pointsMap`: the morphism `AffinePointComparison.map`
  recovered from the action of a homomorphism `φ` of affine group schemes on affine
  points, `Functor.whiskerLeft (algSpec R).rightOp (pointsMap φ)`, is `φ`. Proof:
  `AffinePointComparison.hom_ext` and `AffinePointComparison.map_points`.
- `normalizedCoverMap α` (an abbreviation): the map
  `FixedWeil.pointFunctor (Local.cameralAction α) (Local.characterAction P) ⟶
  FixedWeil.pointFunctor (Local.normalizedAction α) (Local.characterAction P)`
  pulling characters back along the normalization
  `NormalizedCover.pullback Ω[[t]] Ω((t)) (Local.cameralAlgebra α)`. It is literally
  the middle factor of `normalizedComparison`, which is
  `g ≫ FixedWeil.coverMap … ≫ d.inv`.
- `normalizedCoverMap_app_apply`: its value formula, `Units.val` of the value at `m`
  is `Algebra.TensorProduct.map (Local.normalizationMap α) (AlgHom.id _ A)` applied
  to the value of `χ` at `m` (`rfl`).
- `IsCameralDiscSquare α f g d` (a `Prop`, assuming
  `Module.Finite Ω[[t]] (Local.cameralAlgebra α)`): the square of functors on
  `Ω[[t]]`-algebras
  `(f on affine points) ≫ d.hom = g ≫ normalizedCoverMap α`.
  This is an integral statement: it is asked on all `Ω[[t]]`-algebras, not only on
  `Ω((t))`-algebras.
- `groupHom_eq_of_square`: for `G`, `H` with affine total spaces, a square gives
  `groupHom f = AffinePointComparison.map (normalizedComparison Ω((t)) … g d)`.
  Proof: by the square, `normalizedComparison … g d` equals the action of
  `groupHom f` on affine points composed with `d.hom ≫ d.inv = 𝟙`, and
  `map_pointsMap` recovers `groupHom f`.
- `isCameralDiscMap_of_square`: `IsCameralDiscMap α f` from affineness of the total
  spaces of `G` and `H`, smoothness of both, finiteness of the cameral cover over
  `Ω[[t]]`, invertibility of `g` on `Ω((t))`-algebras, `FixedWeil.TangentComparison g`
  and the square. The identity of `IsCameralDiscMap` is `groupHom_eq_of_square`; the
  other conditions are passed through.

## Use

To prove `IsCameralDiscMap α f` for a concrete `f`, choose `g` and `d`, and check the
square pointwise with `normalizedCoverMap_app_apply`: for every `Ω[[t]]`-algebra `A`,
point `x` of `G` and character `m`, the value of `d.hom` at the image of `x` is the
normalization map applied to the value of `g x`.
