# Two finite-place isolations from the global comparison

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.7, pp. 1238–1240, the authors apply X.7.2, return to the
geometric side, and express (2) by stable transfer. They first leave one
place free to prove the kernel implication (3). They then isolate the
class in the sum over places after introducing the multipliers.
`GlobalKeys.Statement` gives a conditional version for the finite places
of a fixed level, allowing linear combinations at the transfer step.

## Global tests and simultaneous transfer values

Fix `S : FiniteEpsilon.Family R V` and `T : FiniteEpsilon.Expansion S`.
For each test family \(f\) and each index \(j\) of `T.terms`, `values`
records the pair
\[
 \bigl(\mathrm{transfer}_{j}(S.\mathrm{total}(\otimes f_i)),
       \mathrm{transfer}_{j}(S.\mathrm{constants}(\otimes f_i))\bigr).
\]
The first entry sums the changes at finite places. The second uses
only finite constant terms and occurs when the change is at infinity.
`Presented` requires a `GeometricVanishing.Presentation` of \(f\),
including the comparison data for the inserted tests, and coordinates
for the individual stable transfers of its selected Levi. The two
coefficients of `T` must match these coordinates at the infinite test,
and the evaluated mixed tensor must be the test in the presentation.

`Spanned` means that the whole array lies in the complex linear span
of the arrays for presented families with this same `T`. The coefficients
of a linear combination must work simultaneously for all indices and
both entries. This condition is a linear extension of using a presented
family directly. The first conclusion is \(T.\mathrm{sum}(f)=0\)
for every such array.

## Isolation and scope

`Inputs` collects the geometric comparison and its hypotheses,
`TransferredRows.Statement`, and the finite isolation results and local
laws used by `FiniteKeys.Statement`. For the first isolation, `Coverage`
retains the local condition of `PadicKey` and requires density of `rows`
for each datum. Empty rational fibres are included. Otherwise, for each
allowed input at the free place one needs a selected term with nonzero
first coefficient, two separating places for each competitor, the local
test conditions `Sites`, and the span condition for the prescribed tests.
This gives a unique normalized system satisfying finite key hypothesis 1
in the sense of `FiniteKeys.Canonical` (X.3.5, pp. 1164–1165).

For `KeySum.SumData` and a `FiniteKeys.Selection` impose the span
condition for the tests prescribed with no free place. There exists
an isolating family realizing these values and giving zero expansion.
Every system satisfying the finite multiplier identities then satisfies
\[
 \sum_{i\in V}\epsilon_i(M',\delta_i)
 +\sum_{v\mid\infty}
   \frac{(P.U\,x).\mathrm{changed}(v)}{(P.U\,x).\mathrm{ordinary}(v)}
 =0
\]
at the chosen index \(x\). The finite terms here are `Family.value`
on the localized row. Construction of the global presentations,
verification of coverage and selection, and identification of the
infinite ratios with local multipliers remain separate mathematical
inputs to the full argument.
