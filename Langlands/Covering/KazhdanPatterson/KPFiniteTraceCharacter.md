# Character comparison for finite weighted sums of traces

`kpFiniteTraceCharacter` proves `KPFiniteTraceCharacterStatement`. Work over a characteristic-zero nonarchimedean local field containing the specified primitive root of unity with the local splitting data, Hilbert pairing and torus assumptions of `KPCharacterLiftOfTraceStatement`. Given Haar measures on the linear center and covering group, choose Haar measures on the linear group and covering center. Fix a faithful coefficient character and a linear central character with open kernel.

Suppose a finite weighted sum of traces of irreducible admissible covering representations equals $C$ times an irreducible admissible linear trace on centrally matching pairs with regular semisimple determinant-power support upstairs. At every $x$ with regular semisimple power, write $a_i$ for the covering character values at the corrected star of $x$ and $b(t)$ for the linear character values at the roots of $x^n$. With $m_i$ the given weights, $\Delta$ the Weyl factor and $R(x,t)$ the corrected lift ratio, the conclusion is

$$
\Delta(x^n)|n|_F^r \sum_{i\in s} m_i a_i
= C\sum_{t^n=x^n}\Delta(t)b(t)\varepsilon(R(x,t)).
$$

## Derivation

`kpLocalSheetMeasure` supplies the linear measure and `kpRegularStarPullbackTest` supplies the covering center measure and matching pullbacks. Character values exist by `coverRegularValues` and `ordinaryRegularSemisimpleCharacterValues_charZero`. Apply `kpRegularStarLocalValue` to the finite linear combination of covering distributions using the trace hypothesis on the matching pullbacks. By `JacquetLanglands.hasLocalValue_sum`, the same distribution has the weighted sum of character values as local value. Uniqueness and nonvanishing of the degree and Weyl factors yield the identity.
