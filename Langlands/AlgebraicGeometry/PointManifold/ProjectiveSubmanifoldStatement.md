# Chow's theorem for compact complex submanifolds of projective space

Module `Langlands.AlgebraicGeometry.PointManifold.ProjectiveSubmanifoldStatement`,
namespace `Langlands.AlgebraicGeometry.PointManifold`. The module states the
proposition `ProjectiveSubmanifoldAlgebraicityStatement` and does not prove it.

## Statement

Projective `N`-space over `ℂ` is the scheme `ProjectiveSpace ℂ N`, the Proj of
the polynomial ring in `N + 1` variables (module
`Langlands.AlgebraicGeometry.ProjectiveSpace`), seen as the object
`Over.mk (projectiveSpaceToSpec ℂ N)` of `Over (Spec (CommRingCat.of ℂ))`. Its
structure morphism is smooth of relative dimension `N`
(`ProjectiveSpace.smoothOfRelativeDimension_projectiveSpaceToSpec`, module
`Langlands.AlgebraicGeometry.ProjectiveSpace.SmoothGeometricallyConnected`).
Its complex points `RationalPoint ℂ (Over.mk (projectiveSpaceToSpec ℂ N))`
therefore carry the analytic manifold structure `smoothSchemePointCharts`,
modelled on `Fin N → ℂ` (module
`Langlands.AlgebraicGeometry.PointManifold.SmoothSchemePoints`), with
underlying topology `rationalSchemeTopology`, made a local instance in the
module.

Let `N` and `d` be natural numbers and `M : Type` a compact topological space
with a charted space structure modelled on `Fin d → ℂ` whose atlas is analytic
(`IsManifold 𝓘(ℂ, Fin d → ℂ) ω M`), so `M` is a compact complex manifold of
dimension `d`. Let `φ` map `M` into the complex points of projective `N`-space,
and suppose that

1. `φ` is analytic (`ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin N → ℂ) ω φ`), that is,
   holomorphic;
2. `φ` is injective;
3. the differential `mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin N → ℂ) φ x` is injective
   at every point `x` of `M`, so `φ` is an immersion.

Then there are

- a scheme `X` over `Spec ℂ`, an object of `Over (Spec (CommRingCat.of ℂ))`,
  with `hX : SmoothOfRelativeDimension d X.hom` and `IsProper X.hom`;
- a morphism `i : X ⟶ Over.mk (projectiveSpaceToSpec ℂ N)` over `Spec ℂ` whose
  underlying morphism of schemes `i.left` is a closed immersion;
- an analytic diffeomorphism `ψ` from `M` onto the complex points
  `RationalPoint ℂ X`, the latter with the analytic manifold structure
  `smoothSchemePointCharts hX`;

such that `ψ x ≫ i = φ x` for every `x : M`.

No separation axiom is assumed on `M`: `φ` is a continuous injection into a
Hausdorff space, so `M` is Hausdorff. The image of `φ` is then compact, hence
closed, and `φ` is a homeomorphism onto it. With (3), `φ` embeds `M` as a
closed complex submanifold of `ℙ^N(ℂ)`. The proposition says that this
submanifold is the set of complex points of a smooth closed subscheme `X` of
projective space, and that `φ` identifies `M` with the complex manifold of `X`.

## Relation to the source

J. S. Milne, *Introduction to Shimura Varieties*, in J. Arthur, D. Ellwood and
R. Kottwitz (eds.), *Harmonic Analysis, the Trace Formula, and Shimura
Varieties*, Clay Mathematics Proceedings 4 (2005); literature ID
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
`88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`. Printed
page `p` is PDF page `p + 12`.

- Printed p. 291 (PDF p. 303): a complex manifold is projective if it is
  isomorphic to a closed submanifold of projective space. Theorem 3.11 (Chow
  1949) on the same page: "Every projective complex manifold has a unique
  structure of a nonsingular projective algebraic variety, and every
  holomorphic map of projective complex manifolds is regular for these
  structures."
- Proposition 3.8 (printed p. 290, PDF p. 302) gives the complex manifold
  `V^an` of a nonsingular variety `V`. The atlas `smoothSchemePointCharts` is
  built from étale charts and has the properties (a) and (c) of that
  proposition; see
  `Langlands/AlgebraicGeometry/PointManifold/ProperHolomorphicMapStatement.md`.
  The conclusion that `ψ` is an analytic diffeomorphism is read as
  `M ≅ X^an`.

The first part of Theorem 3.11 is this proposition. By (1)–(3) and the
remarks above, `φ` makes `M` a projective complex manifold. A nonsingular
projective algebraic variety `V` with `V^an ≅ M` is, as a scheme over `ℂ`,
smooth of relative dimension `d` and proper. It comes with a closed immersion
into `ℙ^N` whose analytification is the given embedding.

D. Mumford, *Abelian Varieties*, Tata Institute of Fundamental Research Studies
in Mathematics 5, Oxford University Press, 1970; literature ID
`mumford-abelian-varieties-full-scan`, SHA-256
`9541a2e454c78920d4a41b4a78cac36544cd83e99bd1a221e55f25e3f247dcc3`. Chapter I,
§3 (printed p. 33, PDF p. 21) states the Theorem of Chow: if `X` is a complete
algebraic variety and `Y` a closed analytic subset of `X_hol`, then `Y` is
Zariski closed in `X`. Mumford notes that Chow proved it for `X = ℙ^N`, and
that the general case follows by Chow's lemma. Applied to the image of `φ` in
`ℙ^N`, it gives a closed subvariety `Z` with `Z(ℂ) = φ(M)`. The reduced scheme
`X` of `Z` is the scheme of the proposition. Its smoothness comes from the
regularity of the analytic local rings of the submanifold `φ(M)`: an algebraic
local ring of `X` at a closed point has the same completion as the
corresponding analytic local ring. This comparison of completions is
J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst.
Fourier 6 (1956), which is not among the sources checked for this module.
