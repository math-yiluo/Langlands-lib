# Compact submanifolds cut out by smooth closed subschemes: proof

`closedImmersionSubmanifoldDiffeomorph` proves `ClosedImmersionSubmanifoldDiffeomorphStatement`.
The data are a smooth separated scheme `T` over `Spec ℂ` of relative dimension `N`, a scheme `X`
over `Spec ℂ` smooth of relative dimension `d`, a closed immersion `i : X ⟶ T` over `Spec ℂ`, and
an injective analytic map `s` from a compact complex manifold `M` of dimension `d` to `T(ℂ)` with
injective differentials, whose image is the set of points `p ≫ i`. The theorem produces an
analytic diffeomorphism `ψ : M ≃ X(ℂ)` with `ψ x ≫ i = s x`. Both point sets carry the atlases
`smoothSchemePointCharts`. This is Serre's statement (GAGA, §5) that a Zariski-closed
subvariety carries the analytic structure induced from the ambient space, for a smooth closed
subscheme and the compact submanifold with the same complex points.

## Proof

Write `j p = p ≫ i`. It is injective, because the closed immersion `i.left` is a monomorphism
and points over `Spec ℂ` are determined by their underlying morphisms. It is analytic
(`contMDiff_rationalSchemePointsMap`), a topological embedding
(`isEmbedding_rationalSchemePointMap`), and its differential is injective at every point
(`mfderiv_rationalSchemePointsMap_injective`).

By the image hypothesis, every `s x` is `j p` for a unique `p`; let `ψ x` be this `p`. Then
`j ∘ ψ = s`. The map `ψ` is injective since `s` is, and surjective since every `j p` lies in the
image of `s`. It is continuous because `j` is an embedding and `j ∘ ψ = s` is continuous. The
complex points of the separated scheme `T` form a Hausdorff space (`t2Space_schemePointTopology`,
transported by `rationalSchemePointHomeomorph`), so the continuous injection `s` from the compact
space `M` is a closed embedding. As `s ∘ ψ⁻¹ = j` is continuous, `ψ⁻¹` is continuous.

Analyticity uses the local left inverses of `exists_contMDiffAt_leftInverse_of_mfderiv_injective`.
At `x ∈ M`, the immersion `j` has a left inverse `r` near `ψ x`, analytic at `j (ψ x) = s x`.
Since `ψ` is continuous, `ψ y = r (j (ψ y)) = r (s y)` for `y` near `x`, so `ψ` agrees near `x`
with the analytic map `r ∘ s`. Symmetrically, at `p ∈ X(ℂ)` the immersion `s` has a left inverse
`r'` near `ψ⁻¹ p`, analytic at `s (ψ⁻¹ p) = j p`; continuity of `ψ⁻¹` gives
`ψ⁻¹ q = r' (s (ψ⁻¹ q)) = r' (j q)` for `q` near `p`. Hence `ψ` and `ψ⁻¹` are analytic and form a
`Diffeomorph` of order `ω`, and `ψ x ≫ i = s x` holds by construction.

The two analytic structures on the common image are compared only through the immersion
property of the two embeddings `s` and `j`; the argument computes no local rings of `X`. The
compactness of `M` and the separatedness of `T` are used only to make `ψ⁻¹` continuous.
