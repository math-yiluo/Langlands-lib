# Key changes of row pairs from charted keys

The module `Langlands.Endoscopy.CoTempered.MixedChartedKeys` contains one open statement,
`MixedKeyRows.ChartedKeyChangeStatement`, the definitions it uses
(`MixedKeyRows.ChartedGLMatching`, `MixedKeyRows.ChartedKeys`, `ChartedKeys.change`,
`ChartedKeys.twisted`) and four results with complete proofs:
`ChartedGLMatching.glMatching`, `MixedAmbientFamily.LocalInputs.posGroup`,
`MixedAmbientFamily.LocalInputs.keyData_of_charted` and
`MixedAmbientFamily.LocalInputs.rowsAt_of_charted`. The last two take
`ChartedKeyChangeStatement` as a hypothesis. This file states
`ChartedKeyChangeStatement` and does not prove it.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3 (cited as AGIKMS), §7.6,
case (c) of the final induction step of the proof of (⋆). There the twisted characters of
`π̃_ψ` and `π̃_ψ̂` on `GL_N(E) ⋊ θ` are compared at the two positive keys through one
twisted endoscopic transfer, with one choice of transfer factors and measures. The sign of
the comparison is `β(ψ)` of §4.1, defined by `D(π̃_ψ) =_θ β(ψ) π̃_ψ̂`. In the Library the
two keys are two entries of a packet table (`PacketTable`), and each identifies `GL_N(E)`
and the identity component of its group in its own way. This module reads these
identifications in fixed charts, so that one normalized matching datum gives the
transfer at both keys.

## Why charted keys

`MixedAmbientFamily.LocalInputs.KeyData s P` asks, for a row pair `P`
(`MixedKeyRows.RowPair`) from the positive key of `y` at `s` to the positive key of `x` at
`move s`, for a change of key (`MixedComparisonKeys.KeyChange`) with the sign `P.β`, for
`P.β ^ 2 = 1`, and for the principal Aubert identity of the twisted distribution of that
change. `MixedKeyRows.RowPair.keyChangeOfMatchingData` (module `MixedKeyCharts`) gives such
a change from charts `C, J` and `C', J'` at the two keys, provided the change of GL
coordinates of the pair, `rowChange P.srcRow P.tgtRow = P.srcRow.group ∘
P.tgtRow.group⁻¹`, satisfies `rowChange P.srcRow P.tgtRow ∘ C'.e = C.e`. The GL rows of
different row pairs may identify `GL_N(E)` with the GL group of a key in different ways,
so no single pair of charts meets this condition for every row pair. The data of
`KeyData s P` depends on `P` only through its sign `P.β`. The statement therefore keeps
the Arthur rows, the degree, the sign and the terminal sign of `P`, and replaces its two
GL rows by GL rows read in the charts.

## Contents

Throughout, `X` is a family of A-parameters of the Weil group of `E` of dimensions `d j`
(`N = ∑ j, d j`), `D` is a family of transfers (`PacketTable.Transfers`) for a packet
table `B`, and `a, b` are keys.

- `ChartedGLMatching σ hσ ψW c D X a C e₀`, for a locally compact group `A` with an
  automorphism `θ`, a chart `C : OrbitChart A (D.gl a).glGroup θ (D.gl a).twist` and a
  map `e₀ : A → GL_N(E)`: every Arthur row of `X` (`MixedOperators.ArthurRow`) has a GL
  row `R : MixedOperators.Row … (D.gl a)` with `R.group (e₀ z) = C.e z` for all `z`. So
  every Arthur row is a GL row of `a` whose identification of `GL_N(E)` with the GL group
  of `a`, composed with `e₀`, is the chart.
- `ChartedGLMatching.glMatching`: a charted GL matching is a GL matching
  (`MixedAmbientFamily.GLMatching`), by forgetting the condition on `R.group`.
- `ChartedKeys σ hσ ψW c D X a b hg M`, for `hg : (B.P a).group = (B.P b).group` and a
  normalized matching datum `M : PrincipalCuts.Rational.MatchingData N Q S` over a
  non-archimedean local field `L₀` of characteristic zero. Its fields are:
  - charts `C : OrbitChart (Rational.group Q.dg) (D.gl a).glGroup (rationalPoints.mapEquiv α)
    (D.gl a).twist` and `J : OrbitChart (Rational.group S.dg) (connected (B.group a)) 1 1`
    at `a`, and `C'`, `J'` of the same form at `b`;
  - `uses : D.UsesMatchingData a M C J` and `uses' : D.UsesMatchingData b M C' J'`: at
    both keys the principal matching is the matching of `M` on the tests pulled back along
    the charts;
  - `connects`: `connectedMap hg (J.e z) = J'.e z` for all `z`, so the charts of the
    identity components agree along `hg`;
  - a map `coord` from the rational points of `Q.dg` to `GL_N(E)`;
  - `src : ChartedGLMatching … D X a C coord` and
    `tgt : ChartedGLMatching … D (fun j => swapRep (X j)) b C' coord`: the Arthur rows of
    `X` at `a` and those of the swapped family at `b` are GL rows read in `C` and `C'`
    through the same map `coord`.
- `ChartedKeys.change Kc = Kc.C.e ∘ Kc.C'.e⁻¹`, the change of charts from the GL group of
  `b` to that of `a`.
- `ChartedKeys.twisted Kc β`: the distribution on the GL group of `a` that sends `f` to
  `β` times the twisted character `(D.L b).extendedTheta` of the pullback of `f` along
  `ChartedKeys.change Kc`.

## The statement

`MixedKeyRows.ChartedKeyChangeStatement` (universe parameters
`u uc l t v k i g r o a m`, in this order): for every `p`-adic field `F`, extension `E`,
continuous involution `σ` of `E` over `F` (`hc`), additive character `ψW`, correspondence
`c`, family `X`, packet table `B` with transfers `D`, keys `a, b` with
`hg : (B.P a).group = (B.P b).group`, normalized matching datum `M` over a field `L₀` as
above, and second countable GL groups and identity components at `a` and `b`, every
`Kc : ChartedKeys σ hσ ψW c D X a b hg M` and every row pair
`P : RowPair σ hσ hc ψW c X D a b` give a change of key
`Y : KeyChange D (fieldData F E) a b P.β` with `Y.twisted f = Kc.twisted P.β f` for every
test function `f`.

The conclusion is the comparison of case (c) in the form the Library uses: a change of the
key `a` to `b` with the sign `P.β`, whose twisted distribution at `a` is `P.β` times the
twisted character at `b` transported along the change of charts. That distribution does
not depend on the GL rows of `P`.

## Corollaries

In `MixedAmbientFamily.LocalInputs` (local inputs `L` of the ambient family of the module
`MixedAmbientFamily`, with keys `x, y` and the bijection `L.move` of labels):

- `posGroup s`: the positive factor of `y` at `s` and the positive factor of `x` at
  `L.move s` have the same group. The proof uses `pos.eq` of both choices and the
  hypothesis `L.hp s`.
- `keyData_of_charted hK s Kc hsq hpr`: given `ChartedKeyChangeStatement` (`hK`), charted
  keys `Kc` of a family `Z` for the two positive keys (with `posGroup s`), `P.β ^ 2 = 1` for
  every row pair `P` of `Z` (`hsq`), and the principal Aubert identity
  `J.PrincipalAubert … (Kc.twisted P.β)` at the positive key of `y` for every row pair
  (`hpr`), every row pair `P` of `Z` has key data `L.KeyData s P`. The key change is the
  one of `hK`, and its twisted distribution is `Kc.twisted P.β`. The condition `hsq`
  follows from `TerminalSquareStatement` by `MixedKeyRows.RowPair.β_sq` (module
  `MixedTerminalSquare`).
- `rowsAt_of_charted hK s Z Kc hsq hpr hP`: if moreover `Z` has a row pair (`hP`), there is
  row data `r : L.RowsAt s` whose family is `Z` and has the total character of every
  family with the total character of `Z`. This is `MixedAmbientFamily.LocalInputs.exists_rowsAt`
  applied to `keyData_of_charted`.
