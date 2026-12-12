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

`kpRealCoveredCotangentStep` constructs the continuous lifted rotation
with \(k(0)=1\) and \(k(x+y)=k(x)k(y)\). The covered coroot law supplies
the degree-one half-turn scalar and the positive coroot weight in the cotangent
chart. The quarter-turn comparison recovers the specified lift \(b_1\).
Length-additive composition then gives the integral for \(\tau s\) as the
cotangent-weighted integral of angular evaluations of the shorter integral.

The jet proof curries the joint jet and applies `kpRealCotangentJetNormalization`
using that comparison and the odd endpoint cancellation from the half-turn law. This implements
the simple-reflection reduction in Proposition I.6.1 of Kazhdan and Patterson,
*Metaplectic forms* (1984), p. 102, on jets in the right variable.
