# Representatives of almost compact classes with height support

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 28–29, defines \(I_{ac}(M_v,\zeta_v)\) through the orbital integrals of
functions in \(\mathcal H_{ac}(M_v,\zeta_v)\). Such a function is uniformly
smooth, and its restriction to the preimage of each point of
\(\mathfrak a_{M,v}\) under the height map has compact support. The global
products (3.10)–(3.12′) on pp. 39–40 need function representatives of the
local values \(\varepsilon_M(f_v)\) whose support is controlled in height.
This module constructs such representatives for any almost compact orbital
class whose orbital values vanish off a set of heights.

## Setting

`M` is a Hausdorff, locally compact, totally disconnected group.
`D : HeightChart M B` is a height \(h(g)=o+H(g)\) with a locally constant
homomorphism \(H\), and `D.kernel` is the open subgroup \(\ker H\). The
almost compact tests `D.ac` and the chart notions `cut`, `slice` and
`point` are those of `Langlands.Stabilization.Local.AlmostCompact`. An
`OrbitalChart D ι` and its almost compact quotient `O.almost.Q`, Arthur's
\(I_{ac}(M_v)\), are those of `Langlands.Stabilization.Local.OrbitalExtension`.

## Results

- `height_mul_mul_of_mem_kernel`: \(h(kgl)=h(g)\) for \(k,l\in\ker H\).
- `cut_mem_ac`: for every `b : B → ℂ`, with arbitrary support, the product
  \(g\mapsto b(h(g))\,\varphi(g)\) of an almost compact test \(\varphi\) is
  again almost compact. The level is the intersection of a level of
  \(\varphi\) with \(\ker H\). The slice at `y` is `b y` times the slice of
  \(\varphi\). `acCut` is this product as an element of `D.ac`, and
  `slice_acCut` records the slice formula.
- `exists_isCompact_heightFibre`: an almost compact test vanishes outside a
  compact set on each height fibre \(\{h=y\}\). This is the
  compact-support condition of \(\mathcal H_{ac}\).
- `eval_classOf_acCut`: the orbital value at `i` of the class of
  `acCut D b φ` is `b (O.ht i)` times that of `φ`. The orbit at `i` meets
  only the height fibre of height `O.ht i`.
- `exists_representative_heightSupport`: let `x : O.almost.Q` have
  vanishing orbital value at every `i` with `O.ht i ∉ T`. Then `x` is the
  class of an almost compact test supported in \(\{g: h(g)\in T\}\). Take
  any representative and multiply it by the indicator function of `T`.
  `orbitalQuotient` shows that the class does not change.
- `exists_representative_ambientHeight`: the same with `T` the preimage of
  a set `S` under a map `proj : B → A`. In the application `proj` is the
  projection \(\mathfrak a_{M_v}\to\mathfrak a_{G_v}\), so `proj (D.height g)`
  is the ambient height of \(g\). The representative of `x` has
  - one compact open subgroup of bi-invariance (uniform smoothness),
  - compact support on each height fibre, and
  - ambient height in `S` at every point of its support.

## Application

Take `x` to be the value \(\varepsilon_M(f_v)\) of the local map of
Proposition 3.1. Its orbital values at regular \(\gamma_v\) are the
regular difference
\(I^{\mathcal E}_M(\gamma_v,f_v)-I_M(\gamma_v,f_v)\), by (3.1). The
hypothesis `hx` asks that this difference vanish whenever the ambient
height \(H_{G_v}(\gamma_v)\) lies outside a set `S`, for instance the
heights of the support of \(f_v\). The stable maps of (3.2) and (3.2′) are
treated in the same way. This module does not prove that vanishing. It
also does not treat the central character \(\zeta_v\): heights and supports
here are absolute, not modulo the centre.
