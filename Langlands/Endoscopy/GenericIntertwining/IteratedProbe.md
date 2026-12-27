# Separate parameters for the Weyl integral and the Jacquet test

This is a nonarchimedean reduction of the comparison in AGIKMS v3
§1.7 and Theorem 1.8.1. It permits disjoint initial regions of convergence
for the Weyl operator and the target Jacquet integral.

Fix a Weyl parameter \(z\) where the integral represents \(J_z\),
a section \(f\) there and a smooth inducing representation \(\pi_z\).
For each target integration point \(n\), choose an Iwasawa decomposition
\(\dot w_{\rm long}^{-1}n=p_n k_n\). In the target parameter \(t\) form
the algebraic functional

\[
 \ell_{t,n}=\omega^w\circ
 \big(\delta_{P'}^{1/2}(p_n)(w\pi_t)(\operatorname{pr}_{M'}p_n)\big).
\]

`outerIntegrand` takes the scalar Weyl integral at \(k_n\) against the
smooth average of \(\ell_{t,n}\) from `SmoothRead` and multiplies it by
the inverse character at \(n\). `iterated` integrates this in \(n\).
Only the target parabolic action varies with \(t\).

`iterated_spec` extends \(J_z f\) flatly through \(z\), using the
target compact picture. At \(k_n\) the extended section has the same
value for all \(t\). The weak Weyl formula and parabolic covariance
therefore identify the outer integrand pointwise with the target
Jacquet integrand of that flat family. This proves outer integrability
in the target region without making any measurability assertion about
the chosen Iwasawa factors or exchanging the two integrals.
The given Jacquet continuation supplies a holomorphic extension with
value \(\Omega^w_z(J_z f)\) at \(t=z\).

`Calculation` specifies an independent scalar calculation with analytic
numerator \(a\) and denominator \(b\). If the iterated integral \(I_z(t)\)
satisfies \(b(t) I_z(t)=a(t)\) in the target region, uniqueness gives
\(b(z)\Omega^w_z(J_z f)=a(z)\). The hypotheses \(b(z)\ne0\) and
\(C(z)a(z)=b(z)\) then give the unit comparison. `probeOfIterated`
uses the normalized section of `CellProbe` and needs this calculation
at an accumulating set of Weyl parameters together with multiplicity
one at zero. Neither the evaluation of these scalar integrals nor the
local-factor identity is asserted here.
