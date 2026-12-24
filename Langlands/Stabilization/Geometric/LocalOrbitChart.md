# Orbital charts of ordinary orbital integrals in a height chart

Source: J. Arthur, *A stable trace formula III. Proof of the main
theorems*, §3, p. 28 (`arthur-stable-trace-formula-III`, SHA-256
`47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`).
There Arthur defines \(\mathcal H_{ac}(M_v,\zeta_v)\) as the space of
uniformly smooth \(\zeta_v^{-1}\)-equivariant functions on \(M_v\) whose
restriction to each fibre of the height \(H_{M_v}\) has compact support. He
identifies an element of \(\mathcal I_{ac}(M_v,\zeta_v)\) with a function on
conjugacy classes by means of orbital integrals.

An `OrbitalChart D ι` (module `Langlands.Stabilization.Local.OrbitalExtension`)
is a family of distributions `value i` with heights `ht i`. It is required
to satisfy `atHeight`: cutting a compact test by a function `b` of the
height multiplies `value i` by `b (ht i)`. Its almost compact tests
`almost` evaluate an almost compact function `φ` at `i` as `value i` of the
restriction `D.slice (ht i) φ` of `φ` to the height fibre `ht i`. This
module builds such charts from ordinary orbital integrals
\[
  \int_{M_y\backslash M} f(g^{-1} y g)\,dg ,
\]
`orbitalIntegral y ν f` in the Library, with a given right invariant
measure `ν` on the centralizer quotient (`OrbitalLift.QuotientMeasure`).
It proves that on compact tests and on almost compact tests the chart gives
these orbital integrals. The reason is that the conjugacy class of `y` lies
in the height fibre of `y`. The module is stated for any group `M` with a
height chart `D : HeightChart M B`. At a finite place it applies to the
chart `GlobalKGroup.factorHeightChart` of the module
`Langlands.Stabilization.Geometric.LocalFactorTopology`.

## Contents

- `orbitBorel` (local instance): the Borel σ-algebra on
  `LeftQuotient (twistedCentralizer (MonoidHom.id M) a)`. This is the
  σ-algebra of the measures `OrbitalLift.QuotientMeasure`.
- `HeightChart.height_conj`: `D.height (x⁻¹ * y * x) = D.height y`.
  `HeightChart.height_mul`:
  `D.height (z * g) = D.linear (Additive.ofMul z) + D.height g`. Both
  hold because the height is an additive map of `g` plus a constant, with
  values in a commutative group.
- `twistedOrbitFunction_add` and `twistedOrbitFunction_smul`: the
  ordinary orbit function `twistedOrbitFunction (MonoidHom.id M) y` is
  linear in the test.
- `orbitDistribution y m hint t`: for points `y : ι → M` and measures
  `m t : OrbitalLift.QuotientMeasure (y t)`, the distribution
  `f ↦ orbitalIntegral (y t) (m t).ν f` on `SchwartzBruhat M`. The
  hypothesis `hint` says that the orbit function of every compact test is
  integrable for `(m t).ν`. It gives the additivity of the integral.
- `orbitChart D haar y m hint : OrbitalChart D ι`: Haar frame `haar`,
  height `D.height (y t)` at `t` (`orbitChart_ht`), value
  `orbitDistribution y m hint t`. The condition `atHeight` holds because
  every conjugate of `y t` has the height of `y t` (`height_conj`).
  - `orbitChart_value`: on a compact test `f` the value at `t` is
    `orbitalIntegral (y t) (m t).ν f`.
  - `orbitChart_almost`: for a Hausdorff, locally compact, totally
    disconnected topological group `M` and an almost compact test
    `φ : D.ac`, `(orbitChart D haar y m hint).almost.orbital t φ` is
    `orbitalIntegral (y t) (m t).ν φ.val`. The orbit function of the
    height slice agrees with that of `φ`, since the slice keeps the values
    of `φ` on the height fibre of `y t`.
  - `orbitChart_central`: the same identity on the `ζ⁻¹`-equivariant
    almost compact tests `centralAc D Z ζ`, for the evaluation
    `centralTests`.
- `CentralTranslate Z ι`: pairs of `z : Z` and `t : ι`, for a subgroup
  `Z` of `M`. The subgroup `Z` acts by `z • ⟨z', t⟩ = ⟨z * z', t⟩`
  (`CentralTranslate.smul_def`). By `CentralTranslate.covers`, every
  index is `z • l` for some `z` and some `l` with `l.z = 1`.
- `centralOrbitChart D haar y m hint Z : OrbitalChart D (CentralTranslate Z ι)`,
  for a topological group `M`. The index `⟨z, t⟩` stands for the class of
  `z * y t`. Its height is `D.height (z * y t)`
  (`centralOrbitChart_ht`). Its value is the distribution
  `f ↦ orbitalIntegral (y t) (m t).ν (fun g => f (z * g))`
  (`centralOrbitChart_value`): the orbital integral at `y t` of the left
  translate of `f` by `z`. The condition `atHeight` holds because
  `D.height (z * g⁻¹ y g) = D.height (z * y)`.
  - `centralOrbitChart_value_one`: at `⟨1, t⟩` the value is
    `orbitalIntegral (y t) (m t).ν f`.
  - `centralOrbitChart_value_eq_integral`: if `z` commutes with every
    element of `M`, the value at `⟨z, t⟩` is
    `OrbitalLift.integral (m t) z hz f`. This is the orbital integral at
    `z * y t`, taken with the measure `m t` on the centralizer quotient of
    `y t`; the two centralizers coincide (`OrbitalLift.centralizer_mul`).
  - `centralOrbitChart_almost` and `centralOrbitChart_central`: for a
    Hausdorff, locally compact, totally disconnected `M`, the almost
    compact evaluation at `⟨z, t⟩` of `φ` is
    `orbitalIntegral (y t) (m t).ν (fun g => φ (z * g))`.
  - `isCentralTranslation_centralOrbitChart`: for every character
    `ζ : Z →* Circle`, the chart satisfies `IsCentralTranslation` of the
    module `Langlands.Stabilization.Geometric.LocalCentralEpsilon`. The
    value of a `ζ⁻¹`-equivariant almost compact test at `z • p` is
    `(ζ z)⁻¹` times its value at `p`, because
    `φ (z * x) = (ζ z)⁻¹ * φ x`.

## Scope

The module takes the points `y t`, the quotient measures `m t` and the
integrability `hint` as data. It does not prove that orbital integrals
converge, it does not construct invariant measures, and it fixes no
normalization of the measures. The central translates `⟨z, t⟩` are indices
of the chart: the module does not identify translates that give the same
class.
