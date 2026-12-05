# Compact immersed complex manifolds in smooth complex schemes are Zariski closed

Module `Langlands.AlgebraicGeometry.PointManifold.CompactImmersionStatement`,
namespace `Langlands.AlgebraicGeometry.PointManifold`. The module states the
proposition `CompactImmersionZariskiClosedStatement` and does not prove it. It
imports `Langlands.AlgebraicGeometry.PointManifold.SmoothSchemePoints`, which
provides the analytic atlas `smoothSchemePointCharts`.

## Statement

Let `T` be a scheme over `Spec ℂ`, written as an object of
`Over (Spec (CommRingCat.of ℂ))`. Suppose that its structure morphism is smooth of
relative dimension `N` (`hT : SmoothOfRelativeDimension N T.hom`), separated
(`IsSeparated T.hom`) and quasi-compact (`QuasiCompact T.hom`). Equip the complex
points `RationalPoint ℂ T` with the topology `rationalSchemeTopology` (a local
instance in the module) and the analytic manifold structure
`smoothSchemePointCharts hT`, modelled on `Fin N → ℂ`. A complex point is a
morphism over `Spec ℂ` from the base to `T`.

Let `M` be a compact analytic manifold modelled on `Fin n → ℂ`
(`ChartedSpace (Fin n → ℂ) M`, `IsManifold 𝓘(ℂ, Fin n → ℂ) ω M`,
`CompactSpace M`), with `M : Type`. Let `s : M → RationalPoint ℂ T` satisfy:

- `s` is analytic: `ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin N → ℂ) ω s`;
- `s` is injective;
- `s` is an immersion: for every `x : M` the differential
  `mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin N → ℂ) s x` is injective.

Then there is a closed subset `C` of the underlying topological space of
`T.left` (closed for the Zariski topology) such that a complex point `q` lies in
the range of `s` exactly when the image `q.left (IsLocalRing.closedPoint ℂ)` of
the closed point of `Spec ℂ` lies in `C`.

For complex manifolds, `ContMDiff` of order `ω` is holomorphy. Since `M` is
compact and the topology on complex points is Hausdorff for separated `T`, an
injective holomorphic immersion of `M` is an embedding, so its image is a compact
complex submanifold of `T^an`. The proposition says that every compact complex
submanifold of `T^an` is the analytification of a Zariski-closed subset. The
conclusion is set-theoretic: it names no scheme structure on `C`. The case
`n = 0` says that finitely many complex points form a Zariski-closed set. The
manifold `M` may be disconnected. All its charts are modelled on `Fin n → ℂ` and
the differential of `s` is injective everywhere, so each component of `M` and its
image have complex dimension `n`.

## Relation to the sources

- J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier
  6 (1956), §19 (literature ID `serre-1956-gaga`, SHA-256
  `9898f985dd6932496e26450bfe0beca8655a937032f545b97cebd88d1bc8eb98`; printed
  page `p` is PDF page `p + 1`). Proposition 13 (printed p. 29) is Chow's
  theorem: every closed analytic subset of projective space is algebraic.
  Proposition 14 (printed p. 29) extends it: every compact analytic subset of an
  algebraic variety `X` is algebraic, i.e. Zariski closed. The proposition above
  is Proposition 14 for those compact analytic subsets that are images of
  compact complex manifolds under injective immersions, for a smooth, separated,
  quasi-compact `X`. Serre's proof uses Chow's lemma (a surjection onto `X` from
  a Zariski-dense open of a projective variety, with Zariski-closed graph) and
  Proposition 13.
- Proposition 15 (printed pp. 29-30) deduces from Proposition 14 that a
  holomorphic map from a compact algebraic variety to an algebraic variety is
  regular, by applying Proposition 14 to its graph. The graph of a holomorphic
  map `f : X^an → Y^an` is the image of the injective holomorphic immersion
  `p ↦ (p, f p)` of `X^an` into `(X ×_ℂ Y)^an`, which is the form of the
  hypothesis above.
- J. S. Milne, *Introduction to Shimura Varieties*, in J. Arthur, D. Ellwood and
  R. Kottwitz (eds.), *Harmonic Analysis, the Trace Formula, and Shimura
  Varieties*, Clay Mathematics Proceedings 4 (2005) (literature ID
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
  `88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`; printed
  page `p` is PDF page `p + 12`). Theorem 3.11 (Chow 1949, printed p. 291) states
  that every projective complex manifold has a unique structure of a nonsingular
  projective variety, and that holomorphic maps between projective complex
  manifolds are regular for these structures. It gives the proposition above for
  `T = ℙ^N`. The image of `s` is a closed complex submanifold `S` of `ℙ^N(ℂ)`, so a
  projective complex manifold. By the first clause `S` is a nonsingular projective
  variety. By the second clause the inclusion `S → ℙ^N` is a regular map. Since `S`
  is proper, the image of this map, the set `S` itself, is Zariski closed in `ℙ^N`.

Neither Chow's lemma nor projective embeddings are needed to state the proposition.
A proof can avoid them as well. One route combines Siegel's theorem (on a compact
connected complex manifold of dimension `n`, any `n + 1` meromorphic functions
satisfy a nonzero polynomial relation) with a count of the sheets of the image over
affine space. The count is local: it uses a nonempty affine open subset `W` of an
irreducible component of the Zariski closure of the image, and a Noether
normalization of the coordinate ring of `W`, that is, a finite injective map from a
polynomial ring. A Noether normalization of the whole closure is not available in
general, since the closure need not be affine; for example, when `T = ℙ¹` and `s` is
the identity, the closure is `ℙ¹`, which admits no nonconstant regular map to `𝔸¹`.
