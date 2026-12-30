# From finite elliptic detection to the tempered spectrum of epsilon

The theorem `twistedTemperedEpsilon` proves
[`TwistedTemperedEpsilonStatement`](TwistedTemperedEpsilon.md). Its key
step is to match a tempered linear combination by a single form that
admits the required spectral estimates on **every** height component.

## The measured class and the initial span

Apply [`twistedHaarSchwartz`](TwistedHaarSchwartzProof.md) to the given
comparison, induction, expansion and descent data. This fixes the map
\(E\) into measured cuspidal classes and the lift \(u\) before choosing
spectral data. It also supplies their pairing and representation
identities and the compact open bi-invariance of the lift. Once the
lattice and \(e\) are given, it provides the linear map \(p\) with
\(p(e(y))=y\) on the height image.

For the given tempered tower, `TemperedTower.realization` identifies the
solutions of the slice equations with the compact restrictions of the
unique rational maps. The hypothesized solutions restrict to the given
ordinary maps, so the [common character tower](TwistedTemperedTowerProof.md)
represents those maps. Its trace range at the bottom becomes exactly
`temperedTraces M` under `transportTestClass`, by substitution along the
source-space equality. The given compatibility of bottom slices and
[`TemperedTower.Blocks.rational`](TwistedTemperedThetaProof.md) supply the
remaining coordinate and weighted character hypotheses.

Fix the input \(f\) and Levi measure \(dm=b\,dm_0\). Use the endoscopic
class of \(x=b^{-1}[f]_{dg_0}\). Write \(T\) for the tempered span and
\(U\) for the span of forms with an `EllipticExpansion` for this class.
The measured theorem applies to \(Z=T\cap U\) since the ordinary span
is \(T\) and \(Z\subseteq (T\cap U)+\mathrm{inducedForms}\). This gives
`HasSpectrum` for \(q=[E(f)]_{dm}\) on \(Z\) with rays \(p\circ r\).

## Restriction to compact cuspidal classes

Let \(d\) restrict a compact orbital functional to `cuspCompact M`.
For each generating trace \(\chi\), `EllipticDetection` gives finitely
many \(\rho_i\in Z\) such that
\[
  \bigcap_i \ker(d\rho_i)\subseteq\ker(d\chi).
\]
By `mem_span_of_iInf_ker_le_ker`, \(d\chi\) lies in the span of the
\(d\rho_i\), hence in \(dZ\). The detecting family may depend on
\(\chi\), and the compact cuspidal space may be infinite dimensional.
Since \(d^{-1}(dZ)\) is a submodule, it contains all of \(T\).

At a regular point from a proper Levi, evaluation of a height component
of \(q\) multiplies its zero orbital value by the height indicator.
Thus `component_cusp` puts each component in `cuspCompact M`. For any
\(\chi\in T\), choose \(\psi\in Z\) with \(d\chi=d\psi\). Evaluating on
all these components gives equality of the two coefficient functions in
`detect_coefficients`. Rewriting `EndoscopicSpectrum.Good` by that equality
transfers both rapid decay and the same coroot-rational extension of the
Fourier series to \(\chi\).

Finally, [`orbitalClassCoefficient`](Schwartz/CoefficientProof.md)
identifies the coefficients of \(g=[u(f)]_{dm}\) for the pulled-back
distributions with those of \(q\). This gives both spectral properties
for the same lift whose regular orbital values are the endoscopic
integral minus the ordinary integral at \(x\).
