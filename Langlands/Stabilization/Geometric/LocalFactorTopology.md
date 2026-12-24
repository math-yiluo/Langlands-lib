# Topology and the height chart of a factor at a finite place

Source: J. Arthur, *A stable trace formula III. Proof of the main
theorems*, §3: the definition of \(\mathcal H_{ac}(M_v,\zeta_v)\) on p. 28
and the space \(\mathcal H_{ac}(M_V,\zeta_V)\) of the maps (3.11)–(3.12′)
on pp. 39–40 (`arthur-stable-trace-formula-III`, SHA-256
`47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`).

At a finite place \(v\), Arthur's group \(M_v\) is the group of rational
points of a connected reductive group over the \(p\)-adic field \(F_v\),
with its \(p\)-adic topology, and \(H_{M_v}: M_v\to\mathfrak a_{M,v}\) is
its height. The space \(\mathcal H_{ac}(M_v,\zeta_v)\) of p. 28 is
defined through the fibres of \(H_{M_v}\). Arthur uses without comment
that \(M_v\) is a locally compact, Hausdorff, totally disconnected
topological group and that \(H_{M_v}\) is locally constant. The module
`Langlands.Stabilization.Geometric.LocalFactorBounds` keeps these facts as
hypotheses: the four topological instances on the factor and a height
chart `D` with `D.height = factorHeight`. This module proves them for the
factor `R.factorPoints i (.inr v)` of a global K-group `R` at a finite
place `v`, with the topology `Component.pointTopology`. It then removes
the hypotheses from the two linear representative theorems of that module.

## Contents

- `isLocallyConstant_padicHeight`: for an affine group scheme `M` of
  finite type over a nonarchimedean local field `k`, `padicHeight M` is
  locally constant for `rationalPointTopology k M.X`. Its value at a
  character \(\chi\) is \(-\log q\) times the integer valuation of
  \(\chi(x)\). The Library proves that the projection
  `rationalValuationImageProjection M` to these integer valuations is
  locally constant (`isLocallyConstant_rationalValuationImageProjection`).
  Two points with the same projection have the same height.
- `factorPoints_isTopologicalGroup`, `factorPoints_t2Space`,
  `factorPoints_locallyCompactSpace` and
  `factorPoints_totallyDisconnectedSpace`: the factor at a finite place is a
  Hausdorff, locally compact, totally disconnected topological group. The
  factor is the group of rational points of a component over the
  completion \(F_v\), which is a nonarchimedean local field (local
  instances from `CompletionPadic.topologicalData v`). The four facts are
  `RationalTest.component_group`, `component_hausdorff`,
  `component_locallyCompact` and `component_disconnected` over that field.
  They are theorems, to be activated by `attribute [local instance]`, as
  for the topology `Component.pointTopology` itself.
- `isLocallyConstant_factorHeight`: the full \(p\)-adic height
  `factorHeight` of the factor is locally constant. By definition it is
  the height of the base change of the global component, evaluated at the
  image of the point under the inverse `e.inv` of the localization
  isomorphism. By `Endoscopy.localHeight_restrict`, its value at a
  character \(\chi\) equals the height of the local component at the
  restricted character `characterRestrict e.inv χ`. So it is locally
  constant because the height of the local component is
  (`isLocallyConstant_padicHeight`, with the affine and finite type
  properties `RationalTest.component_affine` and
  `RationalTest.component_finiteType`).
- `factorHeightChart` is the height chart `factorChart` of
  `LocalFactorBounds` built from this local constancy: linear part the
  height homomorphism `factorHeightHom` and origin `0`. By
  `factorHeightChart_height`, its height is `factorHeight`.
- `exists_factorLinear_representatives` and
  `exists_factorLinear_corrected_representatives` are
  `exists_linear_representatives` and
  `exists_linear_corrected_representatives` of `LocalFactorBounds` for the
  chart `factorHeightChart`. They take no topological instance and no chart
  hypothesis. Their remaining hypotheses are those of the originals for
  this chart. For the first, every value `ε f` must vanish at the orbital
  indices none of whose central translates has ambient height in some
  compact set. For the second, every `ε f + κ f` must lie in the range of
  `centralCompactToCentral`. The conclusions are linear representatives
  in `centralAc`, respectively in `centralCompact`, whose underlying
  functions lie in `finiteSupportSubmodule`.

## Scope

The module concerns the factor at one finite place. It does not treat
archimedean places, where the height is not locally constant. It proves
nothing about orbital charts: an `OrbitalChart` for `factorHeightChart`
remains an input of the representative theorems.
