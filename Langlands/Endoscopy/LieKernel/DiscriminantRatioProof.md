# Discriminant ratio on corresponding regular classes (proof)

The module `Langlands.Endoscopy.LieKernel.DiscriminantRatioProof` proves
`Langlands.Endoscopy.LieKernel.DiscriminantRatioStatement` (module
`Langlands.Endoscopy.LieKernel.DiscriminantRatio`) as the theorem
`Langlands.Endoscopy.LieKernel.discriminantRatio`.

## Statement

Let `F` be a nonarchimedean local field of characteristic zero, `K` an algebraic
closure, and `T : LeviTriple A B` a nonstandard triple. It has root bijection
`τ : B.I ≃ A.I` and positive rational root scales `b j`, so that the character map
pulls back the root `β_j` of `B` to `b j • α_{τ j}`. Put `c = ∏_j b j ∈ F`, the product
over all the roots of `B` with both signs, and `r = √|c|`, where `|·|` is the
absolute value normalized by `|ϖ| = q⁻¹` (`LocalField.residueNormalizedAbsoluteValue`).
Then `0 < r`, and for every regular toral point `X` of `A`, every rational `x` in the
stable class `stableToralClass A.pin X` and every rational `y` in
`stableToralClass B.pin (T.lieMap X)`:

- `lieDiscriminant F y = c · lieDiscriminant F x`;
- `0 < lieDiscriminantFactor F x`;
- `lieDiscriminantFactor F y = r · lieDiscriminantFactor F x`.

Here `lieDiscriminant F x` is the determinant of `ad x` on the quotient of the Lie
algebra by the kernel of `ad x`, and `lieDiscriminantFactor F x = √|lieDiscriminant F x|`
(module `Langlands.Endoscopy.Weighted.HyperspecialUnit`). These are the standard
facts that the Weyl discriminant of a regular semisimple element is the product of
its root values, and that a nonstandard correspondence multiplies each root value by
the scale of that root.

## Proof

1. `DiscriminantRatioProof.algebraMap_discriminant`. Let `x ∈ stableToralClass d X`
   with `X` regular. Then `algebraMap F K (lieDiscriminant F x) = X.rootProduct`,
   the product of `X` over all the roots. By definition of the stable class, some
   `g ∈ G(K)` conjugates the base change of `x` to the image, under
   `Lie.kernelBaseChangeLieEquiv`, of the toral vector of a tangent `t` of the split
   torus whose character values are `X`. The discriminant commutes with base change
   (`GeometricLie.discriminant_extend`). It is invariant under the adjoint action
   (`GeometricLie.discriminant_adjoint`) and under Lie algebra isomorphisms
   (`LeviDiscriminant.lieDiscriminant_lieEquiv`). On a regular toral vector it is
   the root product (`GeometricLie.discriminant_coordinates`). That last lemma is
   applied with the identity coordinates `DiscriminantRatioProof.fullCoordinates`
   of the pinning datum on its own split pinning. The tangent condition there is
   the first clause of the stable-class definition.
2. `DiscriminantRatioProof.lieMap_root`. We have
   `T.lieMap X (β_j) = (b j : K) · X (α_{τ j})`. This is
   `Weighted.toralTransport_root` applied to the scaling `T.roots j`, where the
   multiplier `num/den` of `b j` equals `b j` in characteristic zero. Because the
   scales are positive, `T.lieMap` preserves regularity
   (`DiscriminantRatioProof.toralRegular_lieMap`).
3. `DiscriminantRatioProof.rootProduct_lieMap`. Multiplying step 2 over all `j` and
   reindexing the roots of `A` by `τ` gives
   `(T.lieMap X).rootProduct = (∏_j b j) · X.rootProduct`.
4. The main theorem. Steps 1 and 3 give
   `algebraMap F K (lieDiscriminant F y) = algebraMap F K (c · lieDiscriminant F x)`.
   Injectivity of `algebraMap F K` gives the identity in `F`. Since `X` is
   regular, step 1 shows that `lieDiscriminant F x ≠ 0`, and the scales are nonzero,
   so `c ≠ 0`. Positivity of a nonarchimedean absolute value on nonzero elements
   gives `0 < r` and `0 < lieDiscriminantFactor F x`. Multiplicativity of the
   absolute value and `√(ab) = √a √b` for `a ≥ 0` give the ratio of the factors.

No unit hypothesis on the scales is used: the denominators of the `b j` are
invertible in the characteristic-zero field `K`.
