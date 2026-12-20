# The Lie comparison for a compact argument

`CompactLieDescentStatement` isolates the Lie calculation of
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§6.2–3
(pp. 158–173), with the coefficient convention of the *Errata*,
§1 (p. 1). The base field of the model has characteristic zero and
the residue characteristic of the geometric valued field is a prime
\(p\).

`CompactLieData` contains the common elliptic diagram \(X\), the
dual groups, actions, centers and Levi spaces, and a finite unramified
quotient. For each barred Levi it supplies a `BarredLieRow`. At each
elliptic twisted lift and each of its centralizer Levis it supplies
a `LieEvaluation`. These data give the two unprojected systems
`sI` and `sJ`. The sums over the latter Levis use
`EpsilonValues.value` with determinants `X.dJ` and centers `C.Z`.
Thus `endoscopicRegularSum X.twisted innerValues.value` is \(J\),
including the center denominator of §5.6.

The two Lie hypotheses are separate.

* `standard` asks for the ordinary Lie equation over the full regular
  locus of each barred realization with nonzero determinant.
  `ordinary_eq` substitutes `BarredLieRow.weighted_eq` at each such
  Levi and cancels both terms with zero determinant. This identifies
  the determinant-weighted sum `ordinary` of ordinary Lie values with
  \(I\).
* `nonstandard` asks for `PairedRegularIdentity` on the two systems
  of stable Lie evaluations over the full regular loci at every
  common index. The first system is on the cover of \(L^\epsilon\),
  the second on the cover of \(\bar L_{\rm sc}[\bar s']\).
  The first value equals the corrected coefficient times the second.
  This is the orientation of (21), with the inverse in the definition
  of the coefficient as prescribed in the erratum.

At every common index the geometric argument and both
`LieProjection` records in [LieEvaluation](LieEvaluation.md) identify
the ordinary class sums and the covering components. `projected`
uses `DescentProjectionStatement` with this single positive argument
and transports through the stable recursions. It identifies `sI`
with the **second** evaluation at the projected barred argument
and `sJ` with the **first** at the projected original argument.
These are precisely the two evaluation hypotheses of
`InducedPairsStatement` for the comparison \(I=J\).

The statement concludes that `ordinary` equals \(J\). It assumes the
realizations, the two Lie inputs and the indicated geometric and
numerical hypotheses. It does not construct these data from a group
element or identify the original transferred group integral with
`ordinary`.
