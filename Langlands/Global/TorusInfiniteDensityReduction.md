# Density at the archimedean places from the case of $\mathbb Q$

`Langlands.Global.torusInfiniteDensity_of_weilRestriction hW` proves
[`TorusInfiniteDensityStatement`](TorusInfiniteDensity.md) from the hypothesis `hW`. The
hypothesis says that for every number field $F$ and every affine torus $T$ over $F$, locally of
finite type, the Weil restriction `AffineWeil.groupScheme ℚ F T` is a torus over $\mathbb Q$. It
is discharged in
[`TorusInfiniteDensityProof`](TorusInfiniteDensityProof.md) by
[`AffineWeil.isTorus_restriction`](../GroupScheme/Torus/AffineWeilRestrictionTorus.md).

## The argument

This is the reduction recalled in the statement's Markdown: apply real approximation over
$\mathbb Q$ to $W = \operatorname{Res}_{F/\mathbb Q}T$.

1. **Density for $W$.** $T$ is smooth, being a torus. Since $W$ is a torus over $\mathbb Q$,
   `AdelicGroupPoints.denseRange_infinite_rational_of_isTorus W` (module
   `Langlands.Global.AdelicTorusOpenImage`) gives the density of $W(\mathbb Q)$ in the infinite
   adelic points $W(\mathbb A_{\mathbb Q,\infty})$.
2. **A continuous surjection onto $T(F_\infty)$.** Let $a$ be the continuous $\mathbb Q$-algebra
   isomorphism $\mathbb R \cong \mathbb A_{\mathbb Q,\infty}$
   (`RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv`). Define
   $\Psi : W(\mathbb A_{\mathbb Q,\infty}) \to T(F_\infty)$ as the change of coefficients along
   $a^{-1}$ followed by `AdelicWeilRestriction.realPointsEquiv F T`. It is continuous by
   `GroupScheme.continuous_affinePointMap` and
   [`continuous_realPointsEquiv`](WeilRestrictionRealPointsContinuity.md). It is surjective because
   `realPointsEquiv F T` is a bijection and coefficient change along $a$ is a right inverse of
   coefficient change along $a^{-1}$.
3. **Rational points go to rational points.** Let $d \in W(\mathbb Q)$ and let
   $x \in T(F \otimes_{\mathbb Q} \mathbb Q)$ be its image under `AffineWeil.pointsEquiv`. The image
   of $d$ in $T(F_\infty)$ under $\Psi$ equals the image in $T(F_\infty)$ of the rational point of $T$
   obtained from $x$ through $F \otimes_{\mathbb Q} \mathbb Q \cong F$
   (`Algebra.TensorProduct.rid`). This uses `AffineWeil.pointsEquiv_naturality`, the compatibility
   `AdelicWeilRestriction.realPointsEquiv_apply`, and two identities of algebra maps:
   - `Algebra.ofId ℚ 𝔸_ℚ`, the projection to $\mathbb A_{\mathbb Q,\infty}$ and $a^{-1}$ compose to
     `Algebra.ofId ℚ ℝ`;
   - the two $F$-algebra maps $F \otimes_{\mathbb Q} \mathbb Q \to F_\infty$ that arise coincide.
     By `tensorRat_algHom_ext`, an $F$-algebra map out of $F \otimes_{\mathbb Q} \mathbb Q$ is
     unique.

So the image of $W(\mathbb Q)$ under $\Psi$ is dense, by `DenseRange.comp` with the surjective
continuous $\Psi$. It is contained in the image of $T(F)$, which is therefore dense.

## Auxiliary lemmas

- `TorusInfiniteDensityReduction.tensorRat_algHom_ext`: two $F$-algebra maps
  $F \otimes_{\mathbb Q} \mathbb Q \to A$ are equal.
- `TorusInfiniteDensityReduction.affinePointMap_affinePointMap`: two successive coefficient
  changes of affine points equal the change along the composite.
