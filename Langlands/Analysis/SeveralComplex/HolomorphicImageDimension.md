# Holomorphic images of open sets of compact complex manifolds

The module `Langlands.Analysis.SeveralComplex.HolomorphicImageDimension` proves a dimension
count: a holomorphic map from an open subset of a compact complex manifold of dimension `d`
onto the whole of `ℂ^r` forces `r ≤ d`. All declarations are in the namespace
`Langlands.Analysis.SeveralComplex`.

## Main results

```lean
theorem finrank_real_fin_complex (n : ℕ) : Module.finrank ℝ (Fin n → ℂ) = 2 * n

theorem le_of_image_eq_univ {d r : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [CompactSpace M]
    {S : Set M} {Z : M → Fin r → ℂ}
    (hZ : ∀ x ∈ S, ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin r → ℂ) ω Z x)
    (himg : Z '' S = univ) : r ≤ d
```

The first result gives the real dimension of `ℂ^n`. In the second, `M` is a compact complex
analytic manifold modelled on `ℂ^d`. The map `Z : M → ℂ^r` is complex analytic at every point
of the subset `S`, and `S` is mapped onto `ℂ^r`. The set `S` need not be open: holomorphy at each
of its points is all that is used.

## Proof

By compactness, finitely many chart domains of `M` cover `M`. Fix one chart `e` and let `U` be
the set of points of its target whose preimage under `e` lies in `S`. On `U` the map `Z ∘ e⁻¹`
is complex differentiable of class `C¹` at every point, since the inverse chart is analytic on
the chart target (`contMDiffOn_chart_symm`). It is therefore Lipschitz on a neighbourhood of
each point of `U` (`ContDiffAt.exists_lipschitzOnWith`). By Mathlib's
`dimH_image_le_of_locally_lipschitzOn`, the Hausdorff dimension of the image of `U` is at most
that of `U`, which is at most `dimH ℂ^d = 2d` (`Real.dimH_univ_eq_finrank`).

The image `Z(S) = ℂ^r` is contained in the union of these finitely many images. The Hausdorff
dimension of a countable union is the supremum of the dimensions of its members (`dimH_bUnion`),
so `2r = dimH ℂ^r ≤ 2d`.
