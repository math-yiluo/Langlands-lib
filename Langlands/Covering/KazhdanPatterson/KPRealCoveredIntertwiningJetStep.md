# The real covered intertwining step on right-variable jets

`KPRealCoveredIntertwiningJetStepStatement` treats a length-additive product
\(\tau s\) with \(\tau\) the adjacent swap of \(i\) and \(j\). It uses the
canonical upper splitting of the real covered factor. The supplied lifts
\(b_1\) and \(b_2\) lie over \(\tau^{-1}\) and \(s^{-1}\), so \(b_2 b_1\)
lies over \((\tau s)^{-1}\).

Let \(k(\theta)\) be the lifted block rotation. The input is a joint jet of
order \(2+q\) that agrees on \([0,\pi]\) with the shorter integral at right
argument \(k(\theta)k(\pi/2)^{-1}b_1 g(x)\), multiplied by \(\eta(x)\). The
operator on this jet is holomorphic on \(\operatorname{Re} z>-1\). If the
section obeys the inducing and upper invariance laws and all the local
integrands are absolutely integrable, the output at \(x\) on
\(\operatorname{Re} z>0\) is the composite integral at \(g(x)\) multiplied
by \(\eta(x)\) and
\(\Gamma_{\mathbb R}(nz+\epsilon)^{-1}\). Here
\(z=\beta/n+\nu_{s^{-1}i}-\nu_{s^{-1}j}\), and \(\beta\) and \(\epsilon\)
are the exponent and parity of the real component of the Hecke character
for the pulled-back root.

The proof curries the joint jet and applies `kpRealCotangentJetNormalization`.
The covered coroot law supplies the odd endpoint cancellation and the positive
coroot weight in the cotangent chart. The quarter-turn comparison then
recovers the specified lift \(b_1\). Length-additive composition identifies
the iterated integral with the integral for \(\tau s\). This implements
the simple-reflection reduction in Proposition I.6.1 of Kazhdan and Patterson,
*Metaplectic forms* (1984), p. 102, on jets in the right variable.
