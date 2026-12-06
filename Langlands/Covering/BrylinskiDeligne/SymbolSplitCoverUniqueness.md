# Uniqueness of the cover topology for a symbol of bounded exponent

The module `Langlands.Covering.BrylinskiDeligne.SymbolSplitCoverUniqueness`
proves that the push-out `Cover sym S` of
`Langlands.Covering.BrylinskiDeligne.SymbolSplitCover` has at most one cover
topology (`isCoverTopology_unique`). Here \(F\) is a topological field whose
units form an open subset (`IsOpenUnits F`), `sym : ExponentSymbol F A n` is a
Steinberg symbol of bounded exponent with values in a topologized group \(A\),
and `S` is a cover of \(G(F)\) by \(\mathbf K_2(F)\). All declarations are in
the namespace `Langlands.Covering.BrylinskiDeligne.SymbolSplitCover`.

## The lifted big cell

Fix enumerations `neg : Fin m ≃ {negative roots}` and
`pos : Fin r ≃ {positive roots}` of the roots of the simply connected cover.

- `rootLift_zero`: \(\tilde x_\alpha(0)=1\), by additivity of the root lifts.
- `bigCellLift sym S neg pos`: the map \(F^m\times T(F)\times F^r\to\) cover,
  \[
  (a,t,b)\mapsto\prod_i\tilde x_{\mathrm{neg}(i)}(a_i)\cdot\tilde t\cdot
  \prod_i\tilde x_{\mathrm{pos}(i)}(b_i),
  \]
  with products in increasing order of \(i\), where \(\tilde t\) is the image
  under `torusLift` of the distinguished section
  `SymbolTorusCover.sectionMap` at \(t\) of the cover of \(T(F)\) by \(A\).
- `rightHom_bigCellLift`: it lies over the big-cell map
  `SplitK2Cover.bigCellPoint` of \(G(F)\) (module `LocalSplitCoverBigCell`).
  `bigCellLift_origin`: it sends \((0,1,0)\) to \(1\).
- `continuous_bigCellLift`: it is continuous for every cover topology. The
  root lifts and the map from the torus cover are continuous by definition of
  a cover topology, the distinguished section is continuous
  (`SymbolTorusCover.continuous_sectionMap`), and multiplication is
  continuous.

## Neighbourhoods of the identity

`nhds_one_eq_map_bigCellLift`: for every cover topology, the neighbourhood
filter of \(1\) in the cover is the image of the neighbourhood filter of the
origin under \(\Phi=\) `bigCellLift`.

Continuity of \(\Phi\) at the origin gives one inclusion. For the other, let
\(A'\) be a set whose preimage under \(\Phi\) is a neighbourhood of the
origin, and let \(e\) be a chart of the projection \(\pi\) at \(1\). Let \(U\)
be the set of points of the interior of \(\Phi^{-1}(A')\) that \(\Phi\) maps
into the source of \(e\). It is open and contains the origin. The big-cell
map \(\beta=\pi\circ\Phi\) of \(G(F)\) is an open embedding
(`SplitK2Cover.isOpenEmbedding_bigCellPoint`, which needs a topological ring
with open units). So \(W=e.\mathrm{source}\cap\pi^{-1}(\beta(U))\) is an open
neighbourhood of \(1\). For \(w\in W\), write \(\pi(w)=\beta(u)\) with
\(u\in U\). Then \(\Phi(u)\) and \(w\) lie in the source of \(e\) and have the
same image under \(\pi\), so \(w=\Phi(u)\in A'\).

## Uniqueness

`isCoverTopology_unique`: two cover topologies \(\tau,\tau'\) coincide. Both
make the cover a topological group, and both have the same neighbourhoods of
\(1\) by `nhds_one_eq_map_bigCellLift`, since the neighbourhoods of the origin
of \(F^m\times T(F)\times F^r\) do not depend on the topology of the cover.
Two group topologies with the same neighbourhoods of \(1\) are equal
(`IsTopologicalGroup.ext`).

## Origin

Milne, *Algebraic Groups* (Cambridge, 2017), Theorem 21.84 and Summary
21.86, printed p. 451, give the open big cell \(U^-TU^+\). The uniqueness
argument of `LocalSplitCoverUniqueness` applies to the push-out using the
torus chart of `SymbolTorusCover`. The projection is a local homeomorphism
and the lifted big-cell map is continuous for each cover topology, so the
neighbourhoods of \(1\) in the cover are determined by the big-cell chart.
