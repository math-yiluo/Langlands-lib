# Almost compact tests with a central character and their representatives

Source: J. Arthur, *A stable trace formula III. Proof of the main
theorems*, §3, p. 28 (`arthur-stable-trace-formula-III`, SHA-256
`47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`).
Arthur defines \(\mathcal H_{ac}(M_v,\zeta_v)\) as "the space of uniformly
smooth, \(\zeta_v^{-1}\)-equivariant functions \(f_v\) on \(M_v\) such that
for any \(X_v\) in the group \(\mathfrak a_{M,v}=H_{M_v}(M_v)\), the
restriction of \(f_v\) to the preimage of \(X_v\) in \(M_v\) has compact
support". Here uniformly smooth means bi-invariant under one open compact
subgroup. \(I_{ac}(M_v,\zeta_v)\) is given by the invariant orbital integrals
of these functions.

This module adds the central character to the height-chart model of
`Langlands.Stabilization.Local.AlmostCompact` and
`Langlands.Stabilization.Local.OrbitalExtension`. It extends
`Langlands.Stabilization.Geometric.LocalHeightRepresentatives` to
equivariant representatives. These satisfy the support bounds modulo the
centre used for the global products (3.10)–(3.12′) on pp. 39–40.

## Setting

`M` is a Hausdorff, locally compact, totally disconnected group.
`D : HeightChart M B` has height `D.height g = D.origin + D.linear g`.
`Z : Subgroup M` and `ζ : Z →* Circle` are the central data. Equivariance is
`Langlands.TraceFormula.Ordinary.IsEquivariant Z ζ f`, that is,
\(f(zx)=\zeta(z)^{-1}f(x)\). The Lean statements do not require `Z` to be
central. `O : OrbitalChart D ι` is an orbital chart, and `O.almost` is its
test space on `D.ac`.

## Definitions

- `centralAc D Z ζ` is the submodule of `D.ac` of `ζ⁻¹`-equivariant
  tests (`mem_centralAc`). An element of `D.ac` is bi-invariant under one
  compact open subgroup, and its restriction to each height fibre is a
  Schwartz–Bruhat function. So `centralAc D Z ζ` is Arthur's
  \(\mathcal H_{ac}(M_v,\zeta_v)\) in this model.
- `centralTests O Z ζ` is the `Tests` structure on `centralAc D Z ζ` whose
  orbital values are those of `O.almost`, restricted to `centralAc D Z ζ`.
  Its quotient `(centralTests O Z ζ).Q` stands for \(I_{ac}(M_v,\zeta_v)\).
  The same quotient carries both the regular evaluations `eval i` and,
  through the local duals of `Langlands.Endoscopy.Weighted.OrbitalGerm`,
  the singular ones.
- `centralToAlmost O Z ζ` is the linear map
  `(centralTests O Z ζ).Q → O.almost.Q` induced by the inclusion. It
  preserves every orbital value (`eval_centralToAlmost`), and it is
  injective (`centralToAlmost_injective`) because both quotients are
  separated by their orbital values.
- `IsCentralInvariant D Z b` says that the function `b` of the height is
  invariant under the heights of `Z`:
  `b (y + D.linear z) = b y`. An indicator of a set that is stable in both
  directions is invariant (`isCentralInvariant_indicator`).
- `centralSaturation D Z proj S` is the set of heights `y` for which some
  `z ∈ Z` has `proj (y + D.linear z) ∈ S`. It is stable under the heights
  of `Z` (`add_mem_centralSaturation_iff`).

## Results

- `height_mul_left`: `D.height (z * g) = D.height g + D.linear z`.
- `acCut_mem_centralAc`: multiplication by a `Z`-invariant function of the
  height (`acCut` of `LocalHeightRepresentatives`) preserves
  equivariance.
- `exists_centralRepresentative_heightSupport O x T hT hx`. Suppose `T` is
  a set of heights stable under the heights of `Z`, and the orbital values
  of `x` vanish at every index whose height lies outside `T`. Then `x` is
  the class of an equivariant almost compact test that is supported in
  heights in `T`. The proof multiplies any representative by the indicator
  of `T` and uses `eval_classOf_acCut` and `orbitalQuotient`.
- `mul_mem_tsupport`: the closed support of an equivariant function is
  stable under left translation by `Z`.
- `isCompact_tsupport_inter_heightFibre`: for every almost compact test,
  the intersection of its closed support with a height fibre is compact.
  The fibres are clopen because the height is locally constant.
- `exists_centralRepresentative_ambientHeight O proj S x hx`. Here `proj`
  sends Levi heights to ambient heights. Suppose the orbital values of `x`
  vanish at every index `i` for which no `proj (O.ht i + D.linear z)` with
  `z ∈ Z` lies in `S`. Then `x` is the class of some `φ` such that
  1. `φ` is `ζ⁻¹`-equivariant and bi-invariant under a compact open
     subgroup;
  2. on every height fibre the closed support of `φ` is compact, and hence
     lies in `Z K` for a compact `K` (take `z = 1`);
  3. every point `g` of the closed support has a translate `z g`, with
     `z ∈ Z`, that lies in the closed support and has ambient height in
     `S`.

  Points 2 and 3 have the shape of the two conditions of
  `GlobalKGroup.FiniteSupportBounds` in
  `Langlands.Stabilization.Geometric.ComponentSupport`, with the fibres of
  `D.height` for the local height and `proj` for the ambient height. The
  proof applies the previous theorem to `T = centralSaturation D Z proj S`.

## Use and scope

For \(f_v\in\mathcal H(G_v,\zeta_v)\), the support of \(f_v\) lies in
\(Z_vC\) with \(C\) compact. So the classes of \(G_v\) meeting the support
have ambient height in \(H_G(Z_v)+H_G(C)\), and \(S=H_G(C)\) is compact.
The hypothesis `hx` is then the vanishing of
\(\varepsilon_M(f_v,\gamma_v)\) at the classes outside this set. This
vanishing is not proved here.

The module does not construct \(\varepsilon_M(f_v)\) in
`(centralTests O Z ζ).Q`. The construction of
`Langlands.Stabilization.Geometric.LocalAlmostEpsilon` produces classes in
`O.almost.Q`, without equivariance. Whether such a class comes from
`(centralTests O Z ζ).Q` is a separate question, and `centralToAlmost`
determines that preimage uniquely when it exists. The orbital values are
those of the chart. The chart gives no relation between the values at
`Z`-translates of an index.
