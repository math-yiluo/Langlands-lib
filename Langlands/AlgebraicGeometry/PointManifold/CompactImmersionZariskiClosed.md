# Compact immersed complex manifolds are Zariski closed

## Statement

`compactImmersionZariskiClosed_of_compactImageAlgebraicDependence` proves
`CompactImageAlgebraicDependenceStatement → CompactImmersionZariskiClosedStatement`.
The hypothesis is the dependence of `n + 1` regular functions along a compact complex
`n`-manifold (Siegel's bound). The conclusion is that the image of an injective analytic
immersion of a compact complex manifold into the complex points of a smooth, separated,
quasi-compact complex scheme `T` is the set of complex points whose closed point lies in
a Zariski-closed subset `C` of `T`. This is Serre's *Géométrie algébrique et géométrie
analytique* (1956), §19, Proposition 14, for such images. Here Siegel's bound replaces
the projective embedding and Chow's theorem used in Serre's proof.

`compactImmersionZariskiClosed` proves `CompactImmersionZariskiClosedStatement`
outright. It applies the implication to `compactImageAlgebraicDependence`, the proof of
`CompactImageAlgebraicDependenceStatement` in the module
`Langlands.AlgebraicGeometry.PointManifold.CompactImageDependenceProof`.

## Proof

Take `C` to be the Zariski closure of the closed points `pt (s x)`, `x ∈ M`. Points of
the image lie over `C`. Conversely let `q` be a complex point with `pt q ∈ C`.

- The complex points of the separated scheme `T` are Hausdorff
  (`t2Space_schemePointTopology`, transported along `rationalPointEquiv`). Since `s` is
  injective and continuous, `M` is Hausdorff as well, so Siegel's bound applies to `M`.
- `M` is locally connected (`ChartedSpace.locallyConnectedSpace`), so its connected
  components are open. By compactness finitely many of them cover `M`. The closure of a
  finite union is the union of the closures (`Finset.closure_biUnion`), so `pt q` lies
  in the Zariski closure of `pt (s(M₀))` for one component `M₀`.
- `M₀` is closed in the compact space `M`, so `s(M₀)` is compact and hence closed.
- Choose an affine open `W` containing `pt q`. The hypothesis gives the dependence
  relations over `W`, and `mem_image_of_mem_closure_of_isPreconnected` gives
  `q ∈ s(M₀)`.

The theorem `compactImmersionZariskiClosed` is this implication applied to
`compactImageAlgebraicDependence`.
