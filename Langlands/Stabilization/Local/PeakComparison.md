# Comparison for individual infinitesimal and outside characters

`PeakComparison.Statement` is a conditional spectral deduction from
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.2, pp. 1228–1230. It isolates the argument on p. 1230,
from the comparison of full distributions through (2) and (3) to the
identity for each pair. The inputs on the left of the implication
include the central translation and proper induction results used for
X.5.11, p. 1219, regularity of the ambient and transferred traces,
the discrete decomposition, pair evaluation and Hecke separation.

Fix a proper Levi map, discrete models for the ambient group and the
Levi, the realization of the ambient coefficients and the endoscopic
family with its input and exhaustion hypotheses. Assume compatibility
for every lifted central element and counted discrete spectra for the
ambient normalized action and its inducing sources. Let $V$ contain the
ramified places and take a test $f$ with the unit outside $V$.

## Hypothesis at an enlarged set of places

For each outside Hecke insertion into $f$ and each Hermitian target
$\nu$, assume `AtLevel` for the resulting test $r$ at some $W\supseteq V$.
An outside insertion can change the unit factors. The witnesses,
including $W$, can depend on the insertion and target.

* The initial modulations $g$ start at $r$ and have matching families
  with regular source traces in the sense of `EndoscopicFrequency`.
  The iterates $a$ begin at $g$ and have the unit off $W$. A single
  multiplier $m$ acts on their integrated operators, equals one at
  $\nu$ and contracts every other ambient infinitesimal character
  visible in either initial trace.
* For each central height $X$ and iterate $n$, $h_{X,n}$ is a
  `LeviPeak.Cut`. Its label coefficients are the normalized height
  coefficients of the compact cuts, with the determinant included as
  in `AdelicDiscreteModel`. They are integrable and continuous at zero.
  The frequency functions are their Fourier transforms. At $n=0$ their
  absolute integrals are summable, the estimate needed from X.7.3,
  p. 1231. On every label active at any initial height, the shifted
  multiplier has norm at most one and powers tending to zero almost
  everywhere. For all labels, successive transforms differ by the
  factor $m(\xi_j(p))$ as in the multiplier law of X.7.1, pp. 1227–1228.
  These are simultaneous hypotheses on the two actions of $m$.
* A single nonzero scalar $x$ works for every $X,n$ in these data.
  For each translation with the specified phase, initial value,
  operator recurrence and outside units, once the zero-height Levi
  series is summable there are matches and proper expansions satisfying
  the displayed finite, infinite and induction conditions. For these
  expansions, assuming integrability of the difference, the full
  comparison reads
  $$
    \int D'_{X,n}(p)\,dp=x\sum_j \operatorname{height}(h_{X,n},j,0).
  $$
  `CentralComparison.difference` takes the ordinary discrete and proper
  terms minus the weighted endoscopic discrete and proper terms. This
  input represents (1) after passage to full spectral expansions and
  the two-place cuspidal reduction on the Levi side. The ambient proper
  terms are still present. Summability and integrability in this clause
  are premises for applying the equality.

## Conclusion and scope

Matching presentations exist at the original $V$. For every $\nu,c$,
including non-Hermitian targets, the trace of `S.part d V ν c` agrees
with that of `B.atPair V ν c` on $f$. The normalized model value at
frequency zero equals `B.pairTrace` for every spherical matching
presentation there. The last step uses X.5.4(ii), pp. 1212–1213.

Establishing `AtLevel` for the functions on p. 1228 requires separate
geometric and analytic results. In particular the hypothesis leaves
open the construction of the epsilon tests, the computation of $x$,
the full comparison, the common multiplier realization and the initial
absolute convergence bound. The statement gives the spectral implication
under these conditions.
