# Support bounds for local representatives on a factor at a finite place

Source: J. Arthur, *A stable trace formula III. Proof of the main
theorems*, §3: the definition of \(\mathcal H_{ac}(M_v,\zeta_v)\) on p. 28,
and the maps (3.11), (3.12) and (3.12′) with the space
\(\mathcal H_{ac}(M_V,\zeta_V)\) on pp. 39–40
(`arthur-stable-trace-formula-III`, SHA-256
`47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`).

Arthur's spaces \(I_{ac}(M_v,\zeta_v)\) and \(SI_{ac}(M_v,\zeta_v)\) are
given by invariant and stable orbital integrals of functions in
\(\mathcal H_{ac}(M_v,\zeta_v)\). This is the space of uniformly smooth,
\(\zeta_v^{-1}\)-equivariant functions \(f_v\) on \(M_v\) whose restriction
to the preimage of every \(X_v\in\mathfrak a_{M,v}=H_{M_v}(M_v)\) has
compact support. On p. 40, \(\mathcal H_{ac}(M_V,\zeta_V)\) is defined in the
same way, by compact support on every set
\(M_V^X=\{m\in M_V: H_M(m)=X\}\), and (3.11)–(3.12′) build the maps
\(\varepsilon_M\), \(\varepsilon^M\) and \(\varepsilon^{M'}\) on functions
\(f=\prod_{v\in V}f_v\) as sums over the places
\(v\in V_{\mathrm{fin}}(G,M)\). Each summand is the local value at \(v\)
times a complementary orbital evaluation of the other factors \(f^v\):
the invariant Levi image \(f^v_M(\gamma^v)\) in (3.11), the stable value
\(f^{v,M}(\delta^v)\) in (3.12), and the value
\(f^{v,M'}((\delta')^v)\) of the transfer to the auxiliary group of the
endoscopic datum \(M'\) in (3.12′). A representative of a value of
\(\varepsilon_M(f_v)\) is a function on the factor \(M_v\) at one finite
place \(v\); this module concerns only such local representatives, not the
complementary evaluations.

The Library's `GlobalKGroup.FiniteSupportBounds` (module
`Langlands.Stabilization.Geometric.ComponentSupport`) states the two local
conditions such a function on the factor needs for the global products to
have the support of \(\mathcal H_{ac}(M_V,\zeta_V)\). Here \(Z\) is a
subgroup of the factor points, \(H_{M_v}\) is the full \(p\)-adic height
`factorHeight` with values in the real character dual of the factor over
\(F_v\), and the ambient height is its image under the embedding \(j\) into
\(G\). The conditions are:

1. for every \(y\), the closed support of \(f\) on the height fibre
   \(H_{M_v}^{-1}(y)\) lies in \(Z\cdot C\) for a compact set \(C\);
2. there is a compact set \(B\) in the real character dual of \(G_v\) such
   that every point \(x\) of the closed support has a translate \(zx\),
   \(z\in Z\), that is still in the closed support and whose ambient height
   lies in \(B\).

The structure `LeviProductBounds` of
`Langlands.Stabilization.Geometric.LeviProductSupport` asks for these
conditions in its field `special`, with \(Z\) the image of the central torus
in the factor. This module shows that the local representatives that the
Library constructs in `LocalCentralRepresentatives` and
`LocalCentralEpsilon` satisfy them. It also packages the conditions,
together with equivariance, as a submodule.

## Conventions

Everything is in the namespace
`Langlands.Stabilization.Geometric.GlobalKGroup`, for a global \(K\)-group
`R` over a number field `F`, an index `i`, a morphism `j` of the component
`R.component i` to a group scheme `G` over `F`, and a finite place `v`. The
group `Xv` is `R.factorPoints i (Sum.inr v)`, the points of the
corresponding component of the local group at `v`. `Hv` is the real character
dual of the base change of `(R.component i).G` to the completion \(F_v\). As
in `ComponentSupport`, the completion carries the valuative relation and the
non-archimedean local field structure of `CompletionPadic.topologicalData v`.

The representative theorems are stated for any height chart `D` on `Xv`
whose height `D.height` is `factorHeight` (hypothesis `hD`). The
topological-group hypotheses `[IsTopologicalGroup Xv] [T2Space Xv]
[LocallyCompactSpace Xv] [TotallyDisconnectedSpace Xv]` of that section are
those of `LocalCentralRepresentatives`.

## Results

- `supportBoundsAt_inr`: at a finite place, `SupportBoundsAt` is
  `FiniteSupportBounds` (by definition).
- `factorHeight_mul`, `factorHeight_one`: the height is a homomorphism. The
  proof rewrites through the local-height homomorphism
  `Endoscopy.localHeight`.
- `factorHeightHom` is the height as an additive homomorphism. When the
  height is locally constant, `factorChart` is the height chart with linear
  part `factorHeightHom` and origin `0`. `factorChart_height` says that its
  height is `factorHeight`.
- `finiteSupportBounds_of_fibres`: if \(f\) has compact closed support on
  every height fibre, condition 1 holds with \(C\) that compact set. With
  condition 2 assumed, \(f\) satisfies `FiniteSupportBounds`.
- `mul_mem_tsupport_factor`: the closed support of a `ζ⁻¹`-equivariant
  function is stable under left translation by `Z`. The function's absolute
  value is `Z`-invariant, and its closed support is the closure of its
  support.
- `finiteSupportBounds_of_hasCompactSupportModulo`: an equivariant function
  whose closed support lies in \(Z\cdot C\) for a compact \(C\) (that is,
  `HasCompactSupportModulo Z f`) satisfies both conditions when the height is
  locally constant. Condition 1 holds with the same \(C\). For condition 2,
  every \(zc\) in the support has the translate \(c=z^{-1}(zc)\), which is
  in the support by `mul_mem_tsupport_factor`. Its height lies in the image
  of \(C\), which is finite by `finite_height_image` applied to
  `factorChart`. So \(B\) is the finite, hence compact, image of the heights
  of \(C\) in the ambient dual.
- `finiteSupportBounds_zero`, `FiniteSupportBounds.add`,
  `FiniteSupportBounds.smul`: the conditions hold for `0` and are stable
  under sums and scalar multiples of equivariant functions. For a sum, the
  compact sets are unions, and a translate is taken from the summand in
  whose support the point lies. The translate stays in the support of the
  sum by `mul_mem_tsupport_factor`.
- `finiteSupportSubmodule Z ζ` is the submodule of `ζ⁻¹`-equivariant
  functions `Xv → ℂ` satisfying `FiniteSupportBounds`, and
  `mem_finiteSupportSubmodule` unfolds membership.
- `exists_representative_finiteSupportBounds`: let \(x\) be an equivariant
  almost compact orbital class in `centralTests O Z ζ`. Suppose its orbital
  values vanish at every orbit no `Z`-translate of which has ambient height in
  a compact set \(S\). Then \(x\) is the class of some
  `φ : centralAc D Z ζ` that is bi-invariant under a compact open subgroup
  and lies in `finiteSupportSubmodule`. The proof applies
  `exists_centralRepresentative_ambientHeight` with the ambient height as
  projection and then `finiteSupportBounds_of_fibres`.
- `exists_linear_representatives`: let `ε : H →ₗ[ℂ] (centralTests O Z ζ).Q`
  be a linear map such that each value `ε f` satisfies the vanishing
  hypothesis for some compact \(S\). Then there is a linear
  `r : H →ₗ[ℂ] centralAc D Z ζ` with class `ε f` and values in
  `finiteSupportSubmodule`. It is the linear extension (`Module.Basis.constr`)
  of representatives chosen on the basis `Module.Free.chooseBasis ℂ H`.
  The underlying functions of the representatives chosen for the basis
  vectors lie in `finiteSupportSubmodule`. Hence the preimage of that
  submodule under the linear map sending `f` to the underlying function of
  `r f` contains the basis, so it contains its span, which is all of `H`.
- `exists_compact_representative`: the image under `centralCompactToCentral`
  of an orbital class of tests with compact support modulo `Z` is the class
  of a test in `centralCompact D Z ζ` lying in `finiteSupportSubmodule`. Such
  a test satisfies the conditions by
  `finiteSupportBounds_of_hasCompactSupportModulo`.
- `exists_linear_corrected_representatives`: suppose
  `ε κ : H →ₗ[ℂ] (centralTests O Z ζ).Q` and every `ε f + κ f` lies in the
  range of `centralCompactToCentral`, as in the corrected maps of
  `centralEpsilon_construction` (module `LocalCentralEpsilon`). Then there is
  a linear `r : H →ₗ[ℂ] centralCompact D Z ζ` whose values have class
  `ε f + κ f` and lie in `finiteSupportSubmodule`.

## Scope

The module gives the local inputs at the distinguished finite place. It
proves neither the global identities (3.11)–(3.12′) nor their consequences.
The height-chart hypothesis `hD` and the topological-group instances on
`Xv` are assumptions of the representative theorems. The module does not
derive them from the structure of the local group.
