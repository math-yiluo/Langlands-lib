# Proof of the finite-kernel criterion through the torsion of a semiabelian group

This module proves the statement
`Langlands.AbelianScheme.SemiabelianTorsionImageFiniteKernelStatement` from the module of the
same name. The theorem is

```lean
theorem Langlands.AbelianScheme.semiabelianTorsionImageFiniteKernel :
    SemiabelianTorsionImageFiniteKernelStatement.{u}
```

Let `k` be an algebraically closed field, `ℓ` a prime with `(ℓ : k) ≠ 0`, `G` a commutative
group scheme over `Spec k`, smooth of relative dimension `d` and quasi-compact, and `G'` a
commutative group scheme over `Spec k` with a `SplitSemiabelianPresentation`. Let
`ψ : G ⟶ G'` and `ε : G' ⟶ G'` be homomorphisms such that `ε` maps every `ℓ`-power torsion
`k`-point of `G'` into the image of the `k`-points of `G` under `ψ`, and such that the image of
`ε` has topological Krull dimension at least `d`. Then the scheme-theoretic kernel of `ψ` is
finite over `k`.

## Route

The argument follows the finiteness step of Bosch, Lütkebohmert and Raynaud, *Néron Models*
(1990), §7.4, proof of Proposition 3 (printed p. 183), as described on the page of the
statement. It
differs from the outline there in one respect: the proof does not use that `ψ(G)` is closed nor
the formula `dim G = dim ker ψ + dim ψ(G)`. It works with the closure of the image of `ψ` and
extracts a closed point of `G` isolated in its `ψ`-fibre, from which finiteness of the kernel
follows by translation.

1. *Density* (`SemiabelianPrimePowerTorsion.dense_torsionLocus`, in
   `Langlands/AbelianScheme/SemiabelianPrimePowerTorsionDensity.lean`): the `ℓ`-power torsion
   locus `torsionLocus G'.toGrp ℓ` is dense in `G'`.
2. *Inclusion of images*: if `x` is an `ℓ`-power torsion `k`-point of `G'`, the hypothesis gives
   a `k`-point `y` of `G` with `y ≫ ψ = x ≫ ε`, so `ε` maps the point of `x` to the point
   `ψ(y)`. Hence `ε` maps the torsion locus into the image of `ψ`. As `ε` is continuous and the
   torsion locus is dense, the image of `ε` lies in the closure of the image of `ψ`
   (`image_closure_subset_closure_image`).
3. *Dimension*: the inclusion of subspaces is an inducing map, so
   `d ≤ topologicalKrullDim (range ε) ≤ topologicalKrullDim (closure (range ψ))`
   (`Topology.IsInducing.topologicalKrullDim_le`).
4. *An isolated point*
   (`Langlands.AlgebraicGeometry.IsolatedFibrePoint.exists_isolated_of_le_topologicalKrullDim`,
   in `Langlands/AlgebraicGeometry/IsolatedFibrePointOfDimension.lean`): as `G` is smooth of
   relative dimension `d` and quasi-compact, and `G'` is locally of finite type over `k`
   (it is smooth, `SemiabelianPrimePowerTorsion.smooth_hom`), some closed point `x₀` of `G` is
   the only point of its `ψ`-fibre specializing to `x₀`.
5. *Finite kernel* (`Langlands.GroupScheme.isFinite_kernel_of_isolatedInFibre`, in
   `Langlands/GroupScheme/FiniteKernelOfIsolatedFibrePoint.lean`): by translation every closed
   point is isolated in its fibre, so the kernel, which is `CommGroupScheme.kernel ψ`, consists
   of finitely many closed points and is finite over `k`.

## Supporting modules

- `Langlands/GroupScheme/Torus/SplitTorusPrimePowerTorsionDensity.lean`: the torsion locus and
  its density in a split torus.
- `Langlands/AbelianScheme/SemiabelianPrimePowerTorsionDensity.lean`: density in an extension of
  an abelian variety by a split torus.
- `Langlands/AlgebraicGeometry/IsolatedFibrePointOfDimension.lean`: a closed point isolated in
  its fibre from a lower bound on the dimension of the image.
- `Langlands/GroupScheme/FiniteKernelOfIsolatedFibrePoint.lean`: finiteness of the kernel from
  one isolated closed point.
