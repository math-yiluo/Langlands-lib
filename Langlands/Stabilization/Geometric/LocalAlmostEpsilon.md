# The local maps of Proposition 3.1 with almost compact values

Source: J. Arthur, *A stable trace formula III. Proof of the main
theorems*, §3. This module uses the space \(I_{ac}(M_v,\zeta_v)\) recalled
on pp. 28–29, the auxiliary function \(c\varepsilon_M\) of pp. 32–33, and
the cuspidality argument by descent on p. 34.

The module `Langlands.Stabilization.Geometric.LocalEpsilon` builds the
compactly supported auxiliary class \(c\varepsilon_M(f_v)\). This module
puts that class in the almost compact orbital quotient of
`Langlands.Stabilization.Local.OrbitalExtension` and forms there Arthur's
\[
  \varepsilon_M(f_v)=c\varepsilon_M(f_v)-\bigl(c^{\mathcal E}_M(f_v)-c_M(f_v)\bigr).
\]
It then reduces cuspidality of \(\varepsilon_M(f_v)\) to the descent
formula and the induction hypothesis.

## Setting

`M` is a Hausdorff, locally compact, totally disconnected group with a
`HeightChart` `D` of heights in `B`. An `OrbitalChart D ι` gives orbital
distributions `O.value i` on Schwartz–Bruhat functions, together with a
height `O.ht i` for each index `i`. Two test spaces come from it:

- `O.compact`, whose quotient `O.compact.Q` stands for \(I(M_v)\).
- `O.almost`, on the almost compact tests `D.ac`. Its quotient
  `O.almost.Q` stands for \(I_{ac}(M_v)\).

A function in `D.ac` is bi-invariant under one compact open subgroup,
Arthur's uniform smoothness. Its restriction to each height fibre is
Schwartz–Bruhat, which is compact support along height fibres. The chart
does not encode the central character \(\zeta_v\).

The orbital space `O.compact` is presented over a totally disconnected,
locally compact Hausdorff space `Y` of semisimple classes by
`P : OrbitalSpace O.compact p`. Heights factor through classes: there is
a locally constant `hY : Y → B` with `O.ht i = hY (p i)`. In the
application `hY` is the Harish-Chandra map \(H_{M_v}\) on semisimple
classes.

## Results

**Compact classes and height slices.** `O.ofCompact` includes compact
classes among almost compact classes. `eval_ofCompact` says that it does
not change orbital values. `O.component y` takes the slice at height `y`.
`eval_component` says that its value at `i` is `point y (O.ht i)` times
the almost compact value, so it equals that value when `O.ht i = y` and
is zero otherwise. `eventually_eval_component` says that near a class
`c` an almost compact class agrees with its compact slice at height
`hY c`. In particular every almost compact class is locally orbital, the
hypothesis `compact` of `epsilon_construction` in `LocalEpsilon`.

**Regular elements in the local dual.** `eval_mem_geometricAt` says that
evaluation at a regular index `i` lies in the local dual
`geometricAt A (classFilter q (q i))` at its own class. So the local dual
at a class contains the regular elements of that class as well as the
singular distributions.

**The construction (`almostEpsilon_construction`).** Take the data of
`epsilon_construction`, with the correction now an almost compact class:

- `Φ : H →ₗ[ℂ] (ι → ℂ)` is the regular difference
  \(I^{\mathcal E}_M(\gamma_v,f_v)-I_M(\gamma_v,f_v)\) of (3.1). It can
  also be the stable distribution of (3.2) or (3.2′).
- `κ : H →ₗ[ℂ] O.almost.Q` is \(c^{\mathcal E}_M(f_v)-c_M(f_v)\).
- The germ expansions (3.4)/(3.7) are `expansion`, with finite-dimensional
  local tests `hfin` and germ maps `hg`.
- `bounded` says that the regular values of `Φ f` plus those of `κ f`,
  i.e. \(c\varepsilon_M(f_v,\gamma_v)\), are supported over a compact
  set of classes.

The conclusions are:

1. There is exactly one linear map `ε : H →ₗ[ℂ] O.almost.Q` whose
   regular values are `Φ f`. This is the map \(\varepsilon_M\) of
   Proposition 3.1 and identity (3.1), (3.2) or (3.2′) at regular
   arguments.
2. For any such `ε`, `ε f + κ f` lies in the image of `O.ofCompact`. So
   \(\varepsilon_M(f_v)+c^{\mathcal E}_M(f_v)-c_M(f_v)\) is a compact class,
   as \(c\varepsilon_M(f_v)\) is on p. 33.
3. For every class `c`, the slice `O.component (hY c) (ε f)` at the
   height of `c` takes the value `δ c f τ` at every element `τ` of the
   local dual at `c`. So the singular values of \(\varepsilon_M(f_v)\)
   are the singular differences, which is (3.1) at singular arguments.

**Cuspidality.** `IsCuspidalOn O hY Ind x` says that the height slice of
`x` at each class `c` vanishes on a chosen set `Ind c` of elements of the
local dual at `c`. Arthur calls a function in \(I_{ac}(M_v,\zeta_v)\)
cuspidal when it vanishes at every element \(\rho^{M_v}_v\) induced from
a proper Levi subgroup \(R_v\) of \(M_v\) (p. 29). With `Ind c` the
induced elements of class `c`, `IsCuspidalOn` is this condition.

`isCuspidalOn_of_descent` is the argument of p. 34. Suppose:

- the singular values of `x` are given by `δ · f`, as in conclusion 3;
- at every induced element the singular difference is a finite sum
  \(\sum_L d(L)\bigl(I^{\mathcal E}(L)-I(L)\bigr)\), Arthur's descent
  formula with coefficients \(d^G_{R_v}(M,L_v)\) [A10, (4.5), (7.2)],
  [A11];
- the coefficient of the top index vanishes (\(L_v=G_v\), because
  \(R_v\) is proper in \(M_v\));
- the two terms agree at every other index, by the induction
  hypothesis (1.2).

Then `x` is cuspidal on `Ind`.

## Scope

The descent formula, the vanishing of its top coefficient, and the
induction hypothesis are hypotheses of `isCuspidalOn_of_descent`. They
are not proved here. Neither are the inputs of `epsilon_construction`
(the germ expansions, finiteness of germs and bounded support). This
module does not prove `Local.OrbitalChart.OrbitalExtensionStatement` or
`Local.HeightChart.AlmostCompactStatement`. It uses only the definitions
of `ofCompact`, `component` and `D.ac`.
