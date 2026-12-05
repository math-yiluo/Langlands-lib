# Base change of the classical site functor

Let \(X\) and \(Y\) be schemes over \(\operatorname{Spec}\mathbf C\), both
locally of finite type, and let \(f\colon Y\to X\) be a morphism over
\(\operatorname{Spec}\mathbf C\). The morphism \(f\) is arbitrary: it need
not be étale, smooth or of finite type.

Two functors carry a small étale object \(V\to X\) to the local
homeomorphisms over \(Y(\mathbf C)\):

* base change first, by the scheme fiber product (`etaleObjectPullback`
  of the underlying scheme morphism of \(f\)), and then take complex
  points (`classicalSiteMap Y`);
* take complex points first (`classicalSiteMap X`), and then base change
  the local homeomorphism \(V(\mathbf C)\to X(\mathbf C)\) along the
  continuous map \(f(\mathbf C)\colon Y(\mathbf C)\to X(\mathbf C)\)
  (`TopCat.LocalHomeomorphOver.pullbackSiteMap`).

`classicalSiteMapBaseChangeIsoOf` is a natural isomorphism between these
two functors \(X_{\mathrm{ét}}\to \mathrm{LH}(Y(\mathbf C))\).

## Proof

The fiber product \(V\times_X Y\), with its two projections, is a pullback
square in schemes over \(\operatorname{Spec}\mathbf C\), because the
forgetful functor to schemes reflects pullbacks. The complex point functor
`schemePointTopCatFunctor ℂ ℂ` preserves pullbacks (module
`Langlands.AlgebraicGeometry.PointTopology.SchemePointFiniteLimits`), so it
carries the square to a pullback square of topological spaces. The canonical isomorphism of that square with the chosen pullback
gives the component at \(V\), and it commutes with the two projections.
Naturality in \(V\) is checked after composing with the two projections of
the topological pullback: on the first, it is the image under the point
functor of the formula for the first projection after base change of a
morphism of étale objects; on the second, both sides are the structure
maps to \(Y(\mathbf C)\).

## Source

The functor \(V\mapsto V(\mathbf C)\) from the small étale site to the
classical site is the one used in the proof of Artin's comparison theorem
in J. S. Milne, *Étale Cohomology* (1980), III §3, discussion after
Lemma 3.14, printed p. 118 (PDF p. 132, `milne-1980-etale-cohomology`).
Its compatibility with base change is not stated there; it is the
elementary consequence of the preservation of fiber products by the
complex point functor proved here.

`classicalSiteMapBaseChangeIsoOf_hom_fst` identifies the first projection of this comparison with the complex point map of the first scheme projection.
