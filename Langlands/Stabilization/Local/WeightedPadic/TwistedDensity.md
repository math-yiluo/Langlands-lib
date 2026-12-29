# Twisted distribution density and covariance of tempered traces

## The regular orbital kernel

Let \(F\) be a nonarchimedean local field of characteristic zero in
`Type`, let \(M\) be a `SourceSpace` over \(F\), and write \(H=M.G(F)\).
Use the rational origin \(\delta\) to identify the twisted space with
\(H\) by \(y\mapsto y\delta\). Write \(\theta\) for the action of `M.α`
on \(H\), so \(\delta x=\theta(x)\delta\). Assume `AdmissibleCharacter M`,
meaning that the continuous character \(\omega\) in `M.D` is unitary
and trivial on the \(\theta\)-fixed part of the centre of \(H\).

`TwistedDensityStatement` says that any complex linear form \(T\) on the
compact locally constant tests with
\[
 T(f^x)=\omega(x)T(f),\qquad f^x(y)=f(xy\theta(x)^{-1}),
\]
kills every test whose `M.D.fullIntegral` vanishes at every `Regular M.α`
point. This is the regular version of the density assertion in
Waldspurger §5.5, Remark (2), using Remark (1) to pass from the regular
orbital kernel to vanishing of all orbital integrals. In the rational
chart the full integral at \(p\) is
\[
 D(p)^{1/2}\int_{Z_H(p\delta)\backslash H}
      \omega(g)f(g^{-1}p\theta(g))\,d\dot g
\]
when \(\omega\) is trivial on the full rational centralizer and zero
otherwise. This uses `Source.fullIntegral` and `weightedOrbit`, with the
quotient measure of `M.D.full p`, as in §4.2. The statement imposes no
continuity condition on the linear form. It is an input to the implication
below and is not proved here.

## The trace calculation

`twistedDistribution_pullback_of_intertwines` works with an admissible
representation \(\rho\), a group endomorphism \(\theta\), a linear map
\(A\) and a fixed translating element \(x\) such that
\(\rho(\theta(x))A=cA\rho(x)\). Assume the modular character is one at
\(\theta(x)\). The change of variables in
`BaseChange.integratedAction_twistedConjugation` then gives
\[
 \rho(f^x)A=\rho(x)^{-1}\rho(f)\rho(\theta(x))A
          =c\rho(x)^{-1}\rho(f)A\rho(x).
\]
Taking the finite-rank trace and using `FiniteRankEnd.trace_conjugate`
proves covariance with scalar \(c\).

`TemperedOmega.trace_pullback` applies this calculation to the operator
of a [tempered presentation](TemperedOmega.md). Unimodularity follows
from `HarishChandraSchwartz.rationalPoints_modularCharacter_eq_one` for
the connected reductive group, and `TemperedOmega.intertwines` supplies
\(c=\omega(x)\). The pullback in §2.5 uses the inverse conjugation to
\(f^x\), so its scalar \(\omega(x)^{-1}\) agrees after replacing \(x\)
by \(x^{-1}\). The formula holds for the entire representation, including
reducible presentations, in any carrier universe.

`trace_eq_zero_of_fullIntegral_eq_zero` now applies `TwistedDensityStatement`
to the trace. This gives the implication from the full regular orbital
kernel to the tempered trace kernel in §6.1, by distribution density.
The argument in §6.1 itself uses local integrability of characters.

## Source

J.-L. Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§2.5 p. 36, §§4.1–4.2 p. 103, §5.5 Remarks (1)–(2) p. 126 and §6.1
p. 128. Source ID `waldspurger-2012-formule-traces-locale-tordue`,
SHA-256 `1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`.
