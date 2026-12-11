# Compact subgroups are conjugate into `K`

Module: `Langlands.Representation.RealReductive.CompactSubgroupConjugateStatement`, namespace
`Langlands.RealReductive`.

This file states the theorem and does not prove it.

## Statement

`CompactSubgroupConjugateStatement R`: for a real reductive group `R : RealReductiveGroup 𝔸 G`
with maximal compact subgroup `K = R.maximalCompact` (the fixed points of the Cartan involution
`θ(g) = (g†)⁻¹`), every subgroup `H` of `G` that is compact as a subset of `G` has a conjugate
into `K`: there is `x ∈ G` with `x⁻¹ h x ∈ K` for all `h ∈ H`.

The statement has no hypothesis beyond `R : RealReductiveGroup 𝔸 G` and covers every group of
the class. Such a `G` is an open subgroup of the real points `R.hull` of a real algebraic group.
So it has finitely many connected components (Whitney's theorem on real algebraic sets), which is
the setting of Mostow's form of the theorem below. The proof chosen below does not use this
finiteness directly: it uses the Cartan decomposition `K × 𝔭 ≃ G`, which the Library proves for
the whole class.

## Proof from the literature

The proof in mind is Cartan's fixed point argument on the symmetric space. `G` acts on
`P = {g g† : g ∈ G}` by `g · p = g p g†`. By the Cartan decomposition `P = exp(2𝔭)`, and the
stabilizer of `1` is `K`, so `P ≅ G/K`. With the Riemannian distance of the symmetric space,
`d(p, q) = ‖log(p^{-1/2} q p^{-1/2})‖` for the norm of an `Ad(K)`-invariant inner product on `𝔭`,
`P` is a complete metric space of non-positive curvature on which `G` acts by isometries. The
compact group `H` has bounded orbits, so it fixes a point `p = x x†`. Then
`(x⁻¹ h x)(x⁻¹ h x)† = x⁻¹ p (x†)⁻¹ = 1` for `h ∈ H`, that is, `x⁻¹ h x ∈ K`.

Sources: Helgason, *Differential geometry, Lie groups, and symmetric spaces* (2001 reprint),
Chapter I, Theorem 13.5, pp. 75–76 (Cartan's fixed point theorem for a compact group of
isometries of a complete simply connected Riemannian manifold of non-positive curvature), and
Chapter VI, Theorem 2.1, p. 218 (compact subgroups conjugate into `K`, for symmetric pairs of the
non-compact type). For a Lie group with finitely many components: Mostow, *Self-adjoint groups*,
Ann. of Math. 62 (1955), Theorem 3.1, pp. 47–48, whose proof applies Cartan's fixed point
theorem to `G⁰/M⁰`, identified with a space of positive definite hermitian matrices. For
reductive groups: Borel, *Lie groups and linear algebraic groups I. Complex and real groups*
(Hong Kong lecture notes), §6.7, p. 46 (maximal compact subgroups exist and are conjugate under
`G⁰`, with `G = K · exp 𝔭`).

The other route, averaging a positive definite form over `H` and then using convexity inside the
self-adjoint group, is not the one followed here. The fixed point route uses the metric fixed
point theorem already in the Library.

## Ingredients in the Library

When this page was written, the Library contained:

- the fixed point theorem for bounded isometric group actions on complete metric spaces of
  non-positive curvature (Kaletha–Prasad, Corollary 1.1.19): the statement
  `Langlands.Geometry.Metric.KP.BoundedActionFixedPointStatement`
  (`Langlands/Geometry/Metric/KPFixedPointStatement.lean`) and its proof
  `Langlands.Geometry.Metric.KP.boundedActionFixedPoint`
  (`Langlands/Geometry/Metric/KPBoundedActionFixedPointProof.lean`), with non-positive
  curvature in the sense of `Langlands.Geometry.Metric.KP.IsNonpositivelyCurved`
  (`Langlands/Geometry/Metric/KPDefinitions.lean`);
- the Cartan decomposition `K × 𝔭 ≃ G` (`cartanDecomposition`,
  `Langlands/Representation/RealReductive/CartanDecompositionProof.lean`).

At that time the Library had no declaration for the metric space `P ≅ G/K` itself. That
covers the distance `d`, its completeness, its non-positive curvature in the sense of
`IsNonpositivelyCurved` (the semi-parallelogram law, a consequence of the fact that the
exponential map of `P` at each point does not decrease distances), and the isometric action of
`G`.

## Use

An elliptic regular `γ` has compact centralizer in `⁰G`; applied to that centralizer, which
contains `γ`, the statement conjugates `γ` into `K`. This reduces the Euler–Poincaré orbital
integrals at elliptic regular elements to elements of `K`.
