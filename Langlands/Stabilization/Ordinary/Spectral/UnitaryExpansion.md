# The unitary term and the two proper contributions

In Arthur, *A stable trace formula I*, §3, pp. 45–50, (3.11)–(3.16),
the unitary term is the ambient Levi term of the invariant expansion.
The differences studied in §10, pp. 143–145, separate the proper Levi
terms in that expansion from the proper inductions within the unitary
term itself.

`UnitaryExpansion L Q t` uses `InducingFamilies`, `GlobalLabels`,
`OutsideData` and `CharacterData` at the specified level. It requires a
`RadiusComparison` relating the unrestricted operator formula to the
local splitting on every Levi. The measure is `spectralMeasure` of the
inducing families, and the full coefficient is `spectralCoefficient`
formed from the discrete terms, outside factors and Weyl ratios. The
ambient ordinary trace is integrated against this coefficient in
`unitary`. Integrability follows from the operator comparison at the
ambient group. Additivity and complex homogeneity follow by integration
of the corresponding trace identities.

* `weighted_eq` removes the ambient term by `invariantAt_split` after
  projection and expansion of the weighted trace. It identifies
  $I_t-I_{t,\mathrm{unit}}$ with the proper invariant weighted integrals
  in `weighted`. `weighted_absolute` uses the integrability assertion
  of `RadiusComparison.expansion`.
* `induced_eq` identifies the unitary term minus the projected discrete
  trace `diagonal` with `induced`. This requires the estimate on the
  lifted test and `TraceAt`, the equality of spherical and ordinary
  trace evaluations. The proof cancels the proper invariant integrals
  in `IntertwiningComparison.invariant_split` using `weighted_eq`.
  `induced_hasSum` expands each remaining measure contribution into a
  convergent sum indexed by spherical classes.

Each of the two proper sums has the weight
$|W_0^M|/|W_0^G|$ on its summand for $M$. The inducing data and comparison
are hypotheses for the ordinary side. This calculation does not identify
the endoscopic counterparts of the proper terms.
