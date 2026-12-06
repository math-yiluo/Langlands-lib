# The big cell of \(G(F)\) in the root points of the Steinberg group

The module `Langlands.Covering.BrylinskiDeligne.LocalSplitCoverBigCell`
proves that the big cell of \(G(F)\), written in the root points of the full
Steinberg group, is open, and that its coordinates are a homeomorphism
(`isOpenEmbedding_bigCellPoint`). Here \(F\) is any topological field whose
group of units is open (`IsTopologicalRing F`, `IsOpenUnits F`), for example
a nonarchimedean local field. All declarations are in the namespace
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover`.

## Setting

`p` is a split pinning of a connected reductive group \(G\) over \(F\) with
maximal torus \(T\). \(C\to D\to G\) is the simply connected cover of the
derived group, with based pinning `q` and Chevalley model `M`. The root point
\(x_\alpha(c)=\) `rootPoint q M α c` is the image in \(G(F)\) of the root
generator of the full Steinberg group. `neg : Fin m ≃ {negative roots}`
and `pos : Fin n ≃ {positive roots}` enumerate the roots of \(C\).
\(G(F)\) and \(T(F)\) carry the topologies of rational points
(`LocalSplitCover.pointTopology`, `LocalSplitCover.torusPointTopology`).

## Points of vector groups and of the cell

- `vecPoint F r a`: the \(F\)-point of the vector group \(\mathbb G_a^r\) with
  coordinates \(a\). `coordinates_vecPoint`, `rationalCoordinates_vecPoint`,
  `vecPoint_rationalCoordinates` compare it with the coordinates of the
  Library. `continuous_vecPoint` and `continuous_rationalCoordinates`: both
  directions are continuous (`VectorCoordinates.rationalCoordinatesHomeomorph`).
- `cellPointEquiv`: the bijection between \(F^m\times T(F)\times F^n\) and the
  \(F\)-points of the cell \(\mathbb G_a^m\times T\times\mathbb G_a^n\)
  (`cellObj`). `cellNeg_cellPointEquiv`, `cellPos_cellPointEquiv`,
  `cellTorus_cellPointEquiv` give its coordinates.
- `continuous_cellPointEquiv`, `continuous_cellPointEquiv_symm`,
  `cellPointHomeomorph`: it is a homeomorphism for the topologies of rational
  points. Points of a fibre product depend continuously on their components
  (`continuous_rationalSchemePointPair`), and composition with a morphism is
  continuous (`continuous_rationalSchemePointMap`).

## Signs

- `signScale ε ε'` multiplies the outer coordinates of
  \(F^m\times X\times F^n\) by fixed scalars. `signHomeomorph` is the
  involutive homeomorphism obtained when every scalar squares to \(1\).
- `rootSign CD α`: the integral sign \(\varepsilon_\alpha=\pm1\) with
  \(x_\alpha(t)=\) `rootMap q M α` evaluated at \(\varepsilon_\alpha t\)
  (`rootPoint_eq_cellRootPoint`). Here `rootMap` is the Chevalley root
  parametrization of \(C\) followed by \(C\to D\to G\), from
  `Langlands.GroupScheme.SimplyConnected.DerivedCoverBigCell`. The sign comes
  from `pinnedSteinbergRoot_eq_rationalPoint`. `rootSign_mul_self`:
  \(\varepsilon_\alpha^2=1\).

## The big cell

- `bigCellPoint q M neg pos`: the map
  \[
  F^m\times T(F)\times F^n\to G(F),\qquad
  (a,t,b)\mapsto\prod_rx_{\mathrm{neg}(r)}(a_r)\cdot t\cdot\prod_rx_{\mathrm{pos}(r)}(b_r),
  \]
  with products in increasing order of \(r\).
- `bigCellPoint_eq`: after rescaling the coordinates by the root signs, it is
  the map on \(F\)-points of the scheme-level big-cell map
  `SplitPinning.DerivedCoverPinning.cellMap`.
- `isOpenEmbedding_bigCellPoint`: `bigCellPoint` is an open embedding. The
  scheme-level map is an open immersion
  (`SplitPinning.DerivedCoverPinning.isOpenImmersion_cellMap`). An open
  immersion induces an open embedding on rational points
  (`isOpenEmbedding_rationalSchemePointMap`), which needs \(F^\times\) open
  in \(F\). The map is the composite of this embedding with
  `cellPointHomeomorph` and `signHomeomorph`. The topologies of rational
  points of the affine schemes \(G\) and \(T\) are the scheme topologies
  (`rationalPointTopology_eq_rationalSchemeTopology`).

## Origin

For a split reductive group over a field, the product map
\(U^-\times T\times U^+\to G\) is an open immersion. Milne, *Algebraic
Groups* (Cambridge, 2017), Theorem 21.84 (printed page 451, PDF page 467),
proves this, and the Library cites
it in `Langlands.GroupScheme.Reductive.SplitBigCellField`. Taking points over
a topological field with open units gives an open subset of \(G(F)\),
homeomorphic to \(F^m\times T(F)\times F^n\). This supplies the open
coordinates used in the proof of `LocalSplitCover.CoverTopologyStatement`.
[Cover topology proof](LocalSplitCoverTopology.md)
