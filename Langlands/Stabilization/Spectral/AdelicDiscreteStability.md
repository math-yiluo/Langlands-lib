# Stability of the discrete subtraction

`AdelicDiscreteStabilityStatement` is the induction step of
Mœglin–Waldspurger, *Stabilisation de la formule des traces (tordue)*,
vol. II, X.5.8, pp. 1216–1218. Let $G$ be quasi-split with an inner
twist and trivial character, as specified by `A`. The proper family
`B` exhausts the relevant elliptic data other than the ambient group.
`B.Inputs` includes the smaller stable semi-finite combinations and the
transfer and finiteness hypotheses of X.5.7. At each level only the
data in `B.E V` contribute on tests with units outside $V$.

## Discrete input

`M.Realizes K S N d` is the discrete spectral identification on the
chosen spectrum. It uses the normalized operators of X.5.1, p. 1206,
at zero spectral parameter, with the central determinant in the test.
The statement sums these traces to `S.trace d` on unit-extended tests.
For a test lift as in `M.IsLift`, the zero-height Fourier coefficients
of the lift have the same sum. The hypothesis on lifts is used only
in this last comparison.

## Geometric and spectral inputs

For each decomposed test having a stably null factor at a displayed place,
`X` supplies the invariant and stable expansions on matching tests in
`TraceExpansion`. The comparison uses the following results.

* The global geometric input from VII.3.3–VII.3.4, pp. 790–792, is the
  vanishing of the **full** invariant trace minus the weighted sum of
  proper stable trace formulas on these tests, as used on p. 1217.
* `H.GeometricInduction` is the proper geometric condition of X.3.5,
  p. 1164. `WeightedTransfer` supplies the indicated implication of
  local stabilization X.4.9, pp. 1201–1202. `Inner` includes the lower
  Levi stability and the local identity-datum correction with its
  stable weighted character vanishing. These apply to the proper
  terms of each expansion. `TripletDescentStatement` supplies the
  coefficient comparison of VI.6.5, pp. 708–710.
* Stable separation uses local spectral detection, the multiplier action
  on the local rows and spherical Hecke insertion. These hypotheses occur
  only in the conclusion concerning the individual projections, in the
  form of X.5.5(i), p. 1213.

## Conclusions

The distribution $SI$ is the subtraction in (2) on p. 1216, with weights
`B.weight` of VI.5.1. It is the trace of a stable semi-finite combination
$b=d-\texttt{B.coefficients}$. Its projection satisfies (2) on p. 1217,

$$b_\nu(c^V)=d_\nu(c^V)-\texttt{B.atPair}\ V\ \nu\ c^V,$$

with the inner transfers indexed by the infinitesimal and spherical
relations. The trace of each projection vanishes on every decomposed test
at $V$ having a stably null factor. The sum over $c^V$ at fixed $\nu$
has finite support on each test with units outside $V$. The resulting
sum over $\nu$ converges absolutely to $SI$ on the test.
