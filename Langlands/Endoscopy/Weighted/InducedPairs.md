# The nonstandard identity at the common elliptic indices

This is the comparison of the two expansions in Waldspurger, *À propos
du lemme fondamental pondéré tordu*, §6.3, pp. 163–173, from the
reindexing through (21) and the application of §3.7. The ratio follows
§1 of the author's errata, p. 1, correcting pp. 140 and 171.

For \(x=(s',\bar L)\) in `X.Common`, `epsilonAt` uses the Levi
corresponding to \(\bar L\), and `barredAt` uses the projection of
the lift \(s'\). An `InducedPair` specifies the pair of covers with
their common action and Levi pair. `DescentCorootData` uses precisely
these data and the placements and actions at \(x\). The original
arguments \(Y,\bar Y\) are split off their respective ambient centers.
Their character values satisfy the equation with the extra center of
\(\bar G\) from §5.3 (p. 151). The square on characters is
`ProjectionSquare`. The first central pullback has a denominator prime
to the residue characteristic.

The two projections represent rational parameters `b₁`, `b₂` regular
in their respective ambient groups. An equivalence `j` of regular
parameter spaces acts by `toralTransport` on representatives.
`InducedPair.Values` supplies two functions on the **full** regular
parameter spaces. The nonstandard input is `PairedRegularIdentity`,
\[
 S_1(b)=c\, S_2(jb).
\]
The §5.7 inputs identify the unprojected epsilon value with \(S_1(b_1)\)
and the barred value with \(S_2(b_2)\). In particular the barred value
uses the projection of \(\bar Y\), as on p. 173.

Three conditional lemmas express how to use the separate comparisons.

* `corresponds` takes the nonzero denominator from `UnitCokernel`,
  applies `ProjectedToralPairStatement` to the original arguments, and
  passes to their Levi Weyl orbits to get \(j b_1=b_2\).
* `inputs` specializes `PlacedDescentCoefficientStatement` at the
  realized diagram. It uses the nonzero barred and fiber indices,
  the realized connected fixed centers and the nonzero Jacobian
  \(d=d_I(\bar L)\) in the definition of the common set.
* `compare` uses the simple coroot matching and the injection on the
  sum of the two lattices supplied by `DescentCoefficientInputs`.
  Applying `DescentCoefficientStatement` gives the two expressions
  for the same ratio. Its final equivalence turns the paired identity
  at `b₁` into equality of the weighted terms.

`InducedPairsStatement` asserts that under `LeviCentralizerSpaces` and
the above inputs at every common index there are realized diagrams
with
\[
 c_J(d)\ne 0,\qquad
 \frac{c_I(d)}{c_J(d)}=[S_1^{\rm lat}:S_2^{\rm lat}]^{-1}=c,\qquad
 c_I(d)\,s_I(e_I x)=c_J(d)\,s_J(e_J x).
\]
Here \(S_i^{\rm lat}\) are the two restricted coroot lattices. The
conclusion includes equality of `barredDescentSum` and
`epsilonDescentSum` with their original indexing and coefficients.
This reduction leaves the construction of the induced pairs, the
field hypotheses for the Lie identities, and both stable projection
evaluations as separate obligations. In particular it makes no
unrestricted central projection assertion for nonintegral arguments.
