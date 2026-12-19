# Lifting matrices into a closed subgroup through specializations

The module `Langlands.GroupScheme.JordanComponents.ClosedLift` concerns an
affine group scheme `Z` over a field `k` with a closed embedding
`ζ : MatrixRepresentation Z n`. It shows that an invertible matrix over a
`k`-algebra `B` is the matrix of a `B`-point of `Z` once enough of its
specializations to `k` are matrices of rational points. The module is internal
infrastructure for the proof of
`Langlands.GroupScheme.JordanComponentsStatement`. All declarations are in the
namespace `Langlands.GroupScheme.JordanComponents`.

## Declarations

- `rationalMatrix_eq_affineMatrix ρ g`: the matrix of a rational point `g`
  equals the matrix of the corresponding `k`-valued affine point
  `rationalPointEquiv k Z.X g`.
- `rationalMatrix_restrict ρ f x`:
  `(ρ.restrict f).rationalMatrix x = ρ.rationalMatrix (x ≫ f.hom.hom)`.
- `isClosedSubgroup_restrict ρ hρ f hf`: the restriction of a closed embedding
  along a closed subgroup is a closed embedding (a composite of closed
  immersions).
- `specialize f y`: the rational point obtained from an affine point
  `y : Z.affinePoints (CommAlgCat.of k B)` along a `k`-algebra map
  `f : B →ₐ[k] k`. `rationalMatrix_specialize` says its matrix is
  `f.mapMatrix` of the matrix of `y`.
- `exists_affinePoint_of_specializations [IsAffine Z.X.left] ζ hζ B e he Φ hΦ`.
  Let `e : J → (B →ₐ[k] k)` be a family that detects zero:
  `(∀ i, e i b = 0) → b = 0`. Let `Φ ∈ GL_n(B)`. Suppose each specialization
  `(e i).mapMatrix Φ` is the matrix under `ζ` of a rational point of `Z`. Then
  `Φ = ζ.affineMatrix _ y` for some `y : Z.affinePoints (CommAlgCat.of k B)`.

## Proof of the lifting statement

View `Φ` as a `B`-point `z` of `GL_n` through
`GeneralLinear.affinePointsEquiv`. Each specialization of `z` along `e i`
factors through `ζ`, by the hypothesis and naturality of the matrix
identification. So every coordinate function `a` of `GL_n` that vanishes on
`Z` (that is, `ζ.hom.hom.left.appTop a = 0`) has evaluation at `z` killed by
every `e i`. That evaluation is therefore zero. Then
`exists_comp_eq_of_evaluation_eq_zero` (from
`Langlands.GroupScheme.ClosedImmersionPointLift`) factors `z` through the
closed immersion `ζ`.

## Origin

This is the scheme-theoretic form of the elementary fact that a point lies on
a closed subvariety when all the defining equations vanish at it. The module
asserts no new literature result.
