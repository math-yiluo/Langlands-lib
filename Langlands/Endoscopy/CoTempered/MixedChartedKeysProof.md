# Key changes from charted GL rows

`MixedKeyRows.chartedKeyChange` proves
`MixedKeyRows.ChartedKeyChangeStatement.{u,uc,l,t,v,k,i,g,r,o,a,m}` in the namespace
`Langlands.Endoscopy.CoTempered`. Its only import is [MixedChartedKeys](MixedChartedKeys.md).
Given charted keys `Kc` at `a` and `b` and a row pair `P`, the theorem constructs a
key change `Y` with sign `P.β` such that `Y.twisted f = Kc.twisted P.β f` for every
test function `f` at `a`.

This is the coordinate comparison used for the positive factors in AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §7.6, case (c). The sign convention comes from twisted Aubert
duality in §4.1. The row pair supplies the terminal sign, and the charted keys
supply a common normalized matching datum. The proof explains why these inputs
suffice even when the original GL rows of `P` use different coordinates.

## Comparing the charts

Apply `Kc.src` to the source Arthur row of `P` and `Kc.tgt` to its target Arthur
row for the swapped family. The resulting GL rows `R` and `R'` satisfy

```
R.group  (Kc.coord z) = Kc.C.e z
R'.group (Kc.coord z) = Kc.C'.e z
```

for every `z`. Replace `srcRow` and `tgtRow` in `P` by these two rows. The new
pair `P'` retains both Arthur rows, the degree equality, the scalar `P.β` and its
terminal sign proof. In particular `P'.β` is definitionally equal to `P.β`.

The map `rowChange R R'` goes from the GL group of `b` to that of `a`. On
`Kc.C'.e z` it first applies the inverse of `R'.group`, recovering `Kc.coord z`,
then applies `R.group`, giving `Kc.C.e z`. This proves the chart condition `hC`.
Since `Kc.C'.e` is surjective, `ContinuousMulEquiv.ext` identifies the whole map
with `Kc.change`, the composite of the inverse target chart and the source chart.

## Transporting a test function

`RowPair.keyChangeOfMatchingData` in [MixedKeyCharts](MixedKeyCharts.md) applies
to `P'` using `hC`, the two matching identities `Kc.uses` and `Kc.uses'`, and the
compatibility `Kc.connects` of the connected charts. It yields `Y` with the
original sign. For the supporting block shape and support proof supplied by
`P'.terminal`, `transport_changeGL` in [MixedKeyChange](MixedKeyChange.md)
identifies `Y.Y.changeGL` with `rowChange R R'`, hence with `Kc.change`.

By `KeyChange.twisted_eq`, `Y.twisted f` is `P.β` times `(D.L b).extendedTheta`
evaluated on the pullback of `f` along `Y.Y.changeGL`. Substituting `Kc.change`
for this map gives exactly `Kc.twisted P.β f`.
