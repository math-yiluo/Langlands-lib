# Central sign from the regular stable data of an arbitrary test

This is an intrinsic refinement of `CentralImage` and `CentralCoefficients`.
The elliptic normalization is taken from Kaletha, *Lectures on the Stable
Trace Formula with Emphasis on SL₂*, Example 3.37 (pp. 74–75). The criterion
for a stable class and its applications to simultaneous transfer are derived
using `StableFunctionals` and `CentralOrbit`.

## Stable sign

Let \(Jf(x)=f(-x)\). The condition `HasStableSign` on a group test \(f_0\) is

\[
 L(Jf_0)=\varepsilon L(f_0)
 \quad\text{for every regular stable functional }L.
\]

Here the functionals are the elliptic sums with torus mass one and the
regular split orbital integrals with compatible quotient measures. For
\(\varepsilon^2=1\), `realStableSign_iff` and `padicStableSign_iff` prove
that this condition is equivalent to the existence in the regular stable
class of \(f_0\) of a test satisfying \(Jf=\varepsilon f\).

Indeed, equality in the stable class is equality on these functionals by
`sameStable_iff_eq_functionals`. If a representative has the given sign,
apply this equality to both \(L\) and \(L\circ J\), which belongs to the
same family. Conversely the average \((f_0+\varepsilon Jf_0)/2\) has the
required sign and the same value as \(f_0\) under every \(L\) by linearity.

## Simultaneous transfer

Fix a Borel Haar measure on the group, a sign as above and any reference
test \(f_0\). Take any family of nonsplit norm-one tori with individual
Borel Haar measures, additive character parameters and pinning parameters.
The group and torus tests are smooth and compactly supported at the real
place and Schwartz–Bruhat in the p-adic case.

* `exists_realTransfers_iff_stableSign` and `exists_padicTransfers_iff_stableSign`
  characterize simultaneous realization of torus tests by a single group
  test of sign \(\varepsilon\) with the regular stable integrals of \(f_0\).
  The conditions are `HasStableSign` on \(f_0\) and `CentralTraceCompatible`
  on the targets. The transfer requirements include the associated genuine
  and compatible auxiliary identities.
* The two `characterIntegrals_iff_stableSign` theorems characterize realization
  of `HasCharacterIntegrals` for the genuine and auxiliary transfers under the
  same group conditions. They require `HasStableSign` on \(f_0\), the real or
  p-adic coefficient conditions of `TraceCharacterImage` and `CentralSupport`
  at every index.

A realizing test witnesses that the stable class admits the sign, and can
itself serve as the reference test for the necessary target conditions.
Conversely choose a sign representative of the stable class and apply the
fixed-sign image theorem with that reference. Transitivity of the stable
relation gives the conclusion for the original \(f_0\).
