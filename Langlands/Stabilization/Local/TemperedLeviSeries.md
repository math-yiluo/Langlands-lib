# Finite-place epsilon series detected by tempered characters

This is a finite-place case of the convergence argument of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.2, pp. 1228–1230, and X.7.3, pp. 1231–1233, especially
(6) and (8). The local defect is the map of VIII.4.4 in the rational
source charts. Allowing a different away test in every summand and
uniform convergence over the height space are derived extensions.

Let \(S\) be a family for a proper adelic Levi over a number field,
with finite set \(V\) of finite places. For an allowed pure test \(f\)
write \(q_i=\epsilon_i(f_i)\). `TemperedLeviSeries.Conditions` requires,
whenever \(q_i\ne0\),

* a positive multiple of each local invariant rational character extends
  from a global invariant character,
* the class \(q_i\) vanishes on the regular rows of proper Levi descent,
* its height coefficients decrease rapidly against `Unitary.trace` on
  `ScalarTraces.spectrum`, the unitary traces represented on compact
  tests by tempered twisted representations.

`TemperedLeviSeries.Statement` assumes the local twisted induction
formulas (`TwistedIwasawa`, `InductionEntries`, `InductionKernel`,
`InductionTrace`, `CentreInduction`), the height lattice, tempered trace,
trace orbit and central vanishing statements, and `ScalarTraces`,
`OrbitDetection`, `CentreHeights`, `EpsilonLift` and `EpsilonBound`.
The adelic inputs are `LeviProduct`, `CutSum`, `PlaceSeries` and the
height, cut, differentiation and spectral convergence statements
listed in `PlaceSeries.Statement`. The counted discrete spectra are
required for the canonical action and the source actions of the adelic
discrete model. These hypotheses allow detection to be derived on
single-height cuspidal tests.

The conclusion supplies compatible place isomorphisms, compact Levi
representatives \(u_i\) of the constant terms, and integrable almost
compact representatives \(g_i\) of \(q_i\). The representative is zero
exactly when \(q_i\) is zero. Each nonzero \(g_i\) has admissible local
Levi character. The total epsilon tensor is the sum of tensors with
\(g_i\) in position \(i\) and the \(u_j\) elsewhere, taken in the almost
compact quotients.

For every family of adelic Levi tests \(v_i\), there is a cut with smooth
height cutoffs whose underlying function is
\[
 a\longmapsto \sum_{i\in V} g_i(x_i)
          \left(\prod_{j\ne i}u_j(x_j)\right)v_i(a^V).
\]
Here \(x_i\) is the local coordinate of \(a\) and \(a^V\) replaces all
components in \(V\) by the identity. Taking a common \(v_i=v\) gives the
usual single away factor. At every level and finite set \(W\) containing
\(V\), the cut tests inherit the outside units of the \(v_i\) with
\(g_i\ne0\).

At any level and \(W\), each spectral height function is continuous,
integrable and recovered everywhere by Fourier inversion. The integrals
of the absolute values of its Fourier transforms are summable over the
labels and bound the respective height functions uniformly. The height
series is summable pointwise and its finite partial sums converge
uniformly in the height.
