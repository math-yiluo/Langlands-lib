# Closed coboundaries for Fréchet coefficient modules

Module `Langlands.Representation.Archimedean.RelativeCoboundaryClosure`, namespace
`Langlands.Archimedean.HarishChandraPair`.

## Mathematical content

Let `P : HarishChandraPair K 𝔤` be pair data with `𝔤` finite-dimensional over `ℂ`, and let
`(ρ, π)` act on a complex vector space `V` that is a Fréchet space (complete, metrizable,
locally convex), every `ρ(k)` and every `π(X)` being continuous. If
`H^{q+1}(𝔤, K; V) = P.cohomology ρ π (q + 1)` is finite-dimensional, then the coboundaries of
degree `q + 1` are closed in the cocycles. Hence a cocycle that is a pointwise limit of
coboundaries is a coboundary.

This is the argument of Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, 2nd ed., proof of Lemma VII.3.3 (printed p. 144).
The alternating maps `𝔤^k → V` carry the topology of pointwise convergence, which is already
given by the evaluations at the finitely many tuples of basis vectors; this identifies them,
and the relative cochains with them, with closed subspaces of a finite product of copies of
`V`. The relative conditions are pointwise equalities, hence closed, and each value of the
differential depends continuously on the cochain. The coboundaries of degree `q + 1` are, as
in `HarishChandraPair.coboundaries`, the cocycles admitting a relative primitive, that is, a
cochain of degree `q` whose differential they are. They are the range of the projection to
the second coordinate of the closed graph of pairs `(h, z)` with `h` a cochain, `z` a cocycle
and `d h = z`. This range has finite codimension `dim H^{q+1}` in the cocycles `Z^{q+1}`,
hence is closed, the spaces being Fréchet spaces. (For a compatible relative complex, where
the differential maps cochains to cocycles, this is the subspace `dC^q` of `Z^{q+1}`, as in
Borel–Wallach. The hypotheses here do not require compatibility, so the differential of a
cochain need not be a cocycle.)

## Declarations

**Cochains with the topology of pointwise convergence.** `PointwiseCochain 𝔤 V k` is a type
synonym of the alternating maps `𝔤^k → V` (`AlternatingMap`), with `equiv` the identification
and `values` the linear map to all functions `𝔤^k → V`. It carries the uniform structure
induced by `values` (pointwise convergence):

- `apply_eq_sum_basis`: multilinear expansion of an alternating map along a basis;
- `range_values`: the image of `values` is the set `alternatingFunctions k` of functions that
  are additive and homogeneous in each argument and vanish when two arguments agree;
  `isClosed_alternatingFunctions` shows it is closed when `V` is Hausdorff with continuous
  scalar multiplication, so the cochains are complete when `V` is;
- `isInducing_basisValues`: for finite-dimensional `𝔤`, the values at the finitely many
  tuples of basis vectors already determine the topology (by multilinear expansion), so the
  cochains are first countable when `V` is;
- instances: uniform additive group, Hausdorff, continuous scalar multiplication by `ℂ`,
  locally convex over `ℝ`, complete, first countable, under the same hypotheses on `V`.

**Closed subspaces.** `pointwiseCochains P ρ π q` and `pointwiseCocycles P ρ π q` are
`P.cochains ρ π q` and `P.cocycles ρ π q` transported to `PointwiseCochain`;
`differentialGraph P ρ π q` is the set of pairs `(h, z)` with `h` a cochain of degree `q`,
`z` a cocycle of degree `q + 1` and `d h = z`. With every `ρ(k)` and `π(X)` continuous:

- `continuous_differential_apply`: each value `(d f)(x)` of the Chevalley–Eilenberg
  differential depends continuously on `f`;
- `isClosed_pointwiseCochains`, `isClosed_pointwiseCocycles`, `isClosed_differentialGraph`.
  The conditions defining cochains (vanishing on `𝔨`, `𝔨`-equivariance, `K`-equivariance) and
  cocycles are closed pointwise conditions.

**`exists_cochain_of_tendsto`.** Let `V` be a Fréchet space (`UniformSpace`,
`IsUniformAddGroup`, `ContinuousSMul ℂ`, `LocallyConvexSpace ℝ`, `FirstCountableTopology`,
`CompleteSpace`, `T2Space`), `𝔤` finite-dimensional, every `ρ(k)` and `π(X)` continuous and
`P.cohomology ρ π (q + 1)` finite-dimensional. Let `c` be a cocycle of degree `q + 1` and
`s : α → L [⋀^Fin (q + 1)]→ₗ[ℂ] V` a family of cocycles, each the differential of a cochain
of degree `q`, with `s a x → c x` along a filter `l ≠ ⊥` for every `x`. Then `c` is the
differential of a cochain of degree `q`.

*Proof.* The set `E = differentialGraph P ρ π q` of pairs `(h, z)` (cochain, cocycle,
`d h = z`) and the cocycles `Z` are closed in Fréchet spaces, hence Fréchet; `Z` is a Baire
space. The projection `T : E → Z`, `(h, z) ↦ z`, is continuous and linear, and its range is
the space `P.coboundaries ρ π (q + 1)` of cocycles admitting a relative primitive; the quotient `Z / range T` is
`P.cohomology ρ π (q + 1)`, finite-dimensional over `ℂ`, hence over `ℝ`. By
`Langlands.Analysis.isClosed_range_of_finite_cokernel` the range of `T` is closed. The
family `s` converges to `c` in `Z` (pointwise convergence) and lies in the range, so `c` does.

**Tensor products with a finite-dimensional space.** `CoefficientTensor V W` is a type synonym
of `V ⊗[ℂ] W` for finite-dimensional `W`, with the uniform structure induced by the
coordinates `coords` along the basis `Module.finBasis ℂ W` (a linear equivalence with
`Fin (finrank W) → V`). It inherits the same instances from `V`. `coords_map` computes the
coordinates of `(A ⊗ B) t`; `continuous_map` shows that `A ⊗ B` is continuous when `A` is;
`tendsto_rTensor` shows that `s a ⊗ 1` converges pointwise to the identity when `s a` does.
