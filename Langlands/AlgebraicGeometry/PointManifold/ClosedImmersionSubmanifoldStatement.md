# Compact submanifolds cut out by smooth closed subschemes

Module `Langlands.AlgebraicGeometry.PointManifold.ClosedImmersionSubmanifoldStatement`,
namespace `Langlands.AlgebraicGeometry.PointManifold`. The module states the
proposition `ClosedImmersionSubmanifoldDiffeomorphStatement` and does not prove
it. It imports `Langlands.AlgebraicGeometry.PointManifold.SmoothSchemePoints`,
which provides the analytic atlas `smoothSchemePointCharts`.

## Statement

Let `T` be a scheme over `Spec ℂ`, written as an object of
`Over (Spec (CommRingCat.of ℂ))`, whose structure morphism is smooth of
relative dimension `N` (`hT : SmoothOfRelativeDimension N T.hom`) and separated
(`IsSeparated T.hom`). Let `X` be a second scheme over `Spec ℂ` whose structure
morphism is smooth of relative dimension `d`
(`hX : SmoothOfRelativeDimension d X.hom`), and let `i : X ⟶ T` be a morphism
over `Spec ℂ` whose underlying morphism of schemes `i.left` is a closed
immersion. Equip the complex points `RationalPoint ℂ T` and `RationalPoint ℂ X`
with the topology `rationalSchemeTopology` (a local instance in the module) and
the analytic manifold structures `smoothSchemePointCharts hT` and
`smoothSchemePointCharts hX`, modelled on `Fin N → ℂ` and `Fin d → ℂ`. A complex
point is a morphism over `Spec ℂ` from the base to the scheme.

Let `M` be a compact analytic manifold modelled on `Fin d → ℂ`
(`ChartedSpace (Fin d → ℂ) M`, `IsManifold 𝓘(ℂ, Fin d → ℂ) ω M`,
`CompactSpace M`), with `M : Type`. Let `s : M → RationalPoint ℂ T` satisfy:

- `s` is analytic: `ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin N → ℂ) ω s`;
- `s` is injective;
- `s` is an immersion: for every `x : M` the differential
  `mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin N → ℂ) s x` is injective;
- the range of `s` consists of exactly the complex points of `T` that factor
  through `i`: a complex point `q` of `T` lies in the range of `s` if and only
  if `p ≫ i = q` for some complex point `p` of `X`.

Then there is an analytic diffeomorphism
`ψ : Diffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) M (RationalPoint ℂ X) ω`, for
the atlas `smoothSchemePointCharts hX` on the target, with `ψ x ≫ i = s x` for
every `x : M`.

## Remarks

The map `p ↦ p ≫ i` on complex points is a topological embedding
(`isEmbedding_rationalSchemePointMap`, module
`Langlands.AlgebraicGeometry.PointTopology.RationalSchemePoints`), in
particular injective. So `ψ x` is the unique complex point `p` of `X` with
`p ≫ i = s x`, and the content of the proposition is that this map `M → X(ℂ)`
and its inverse are analytic. The proposition therefore says that the analytic
structure `smoothSchemePointCharts hX` on the complex points of `X` is the
structure of the submanifold `i(X(ℂ)) = s(M)` of the complex points of `T`.

No separation axiom is assumed on `M`. Since `T` is separated, its complex
points form a Hausdorff space. The Library proves this for the scheme-point
topology (`t2Space_schemePointTopology`, module
`Langlands.AlgebraicGeometry.PointTopology.SchemeHausdorffProofs`), and
`rationalSchemePointHomeomorph` identifies that topology with
`rationalSchemeTopology`. The continuous injection `s` therefore makes `M`
Hausdorff. Since `M` is compact, `s` is a homeomorphism onto its image.

The source `M` and the scheme `X` have the same dimension `d`. If `M` is empty,
the hypothesis on the range says that `X` has no complex points, and `ψ` is the
diffeomorphism between empty manifolds.

## Relation to the sources

J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier
6 (1956); literature ID `serre-1956-gaga`, SHA-256
`9898f985dd6932496e26450bfe0beca8655a937032f545b97cebd88d1bc8eb98`. Printed page
`p` is PDF page `p + 1`. §5 (printed p. 9): if `Y` is a Zariski-locally closed
subset of an algebraic variety `X`, then `Y^h` is an analytic subset of `X^h`,
and the analytic structure of `Y^h` is the one induced by `X^h`. Serre states
this as an immediate consequence of his definition of `X^h` (printed pp. 7-9),
whose charts are algebraic charts onto locally closed subsets of affine spaces.
Being smooth over `ℂ`, `X` is reduced, so `i` identifies `X` with the reduced
closed subvariety `i(X)` of `T`. Applied to `i(X)`, the remark says that the
complex manifold of `X` is the submanifold `i(X(ℂ))` of the complex manifold of
`T`. Since `s` identifies `M` with the same submanifold, this is the
proposition.

The atlas `smoothSchemePointCharts` is built from étale charts (Conrad's
Proposition 5.4), not from Serre's charts. Its relation to the complex
manifold `V^an` of J. S. Milne, *Introduction to Shimura Varieties*,
Proposition 3.8 (printed p. 290; literature ID
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`), is described in
`Langlands/AlgebraicGeometry/PointManifold/ProperHolomorphicMapStatement.md`.
For this atlas the proposition is not a matter of definitions. A closed
immersion is unramified, so the analytic differential of `p ↦ p ≫ i` is
injective at every point. For affine schemes, read in regular charts, the
Library proves this for every formally unramified morphism
(`Analytic.RegularChart.coordinateMap_fderiv_injective`, module
`Langlands.AlgebraicGeometry.PointManifold.Analytic.UnramifiedDifferential`).
The map `p ↦ p ≫ i` is then an analytic embedding of `X(ℂ)` onto the
submanifold `s(M)`, and `ψ` is `s` followed by the inverse of this embedding.
