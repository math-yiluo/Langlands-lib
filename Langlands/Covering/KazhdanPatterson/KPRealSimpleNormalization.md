# The real rank-one angle integral on a cover

The real rank-one integral in Kazhdan and Patterson (§I.6, pp. 101–102) can
be evaluated in the lifted rotation coordinates of `KPRealRankOneAngleLift`.
The hypotheses of `KPRealSimpleNormalizationStatement` give the lifted
chart, left invariance under the upper transvection, the weight of the
positive torus, flatness along the chosen rotation orbit, and cancellation
of the two endpoint values in odd parity.

The amplitude \(\theta\mapsto F_0(k(\theta)g)\) is smooth. At a fixed angle
\(\theta_0\), take an archimedean slice of the right translate of \(F_0\)
at \(k(\theta_0)\). The lifted rotation law expresses the amplitude near
\(\theta_0\) as this slice composed with the rotation by \(\theta-\theta_0\)
inserted at the real place. The insertion and the rotation are smooth.

The chart eliminates the left transvection and contributes the positive
torus weight \((\sin\theta)^{u+1}\). The substitution \(x=\cot\theta\)
contributes \((\sin\theta)^{-2}\), yielding the angle integral of
`KPArchimedeanMellin`. Its holomorphic continuation after multiplication
by the reciprocal real gamma factor at \(nu+\mathrm{parity}\) applies on
\(\operatorname{Re}(u)>-1\). The factor at \(1+nu+\mathrm{parity}\) is
nonzero on \(n\operatorname{Re}(u)>-1\) since its argument has positive
real part. Dividing by this factor gives the normalized coefficient.

`KPRealSimpleNormalizationWithDivisorStatement` includes the value at \(u=0\)
in even parity. In `kpRealSimpleNormalizationWithDivisor`, the denominator
of the quotient there equals \(1\) by \(\Gamma_{\mathbb R}(1)=1\).
The even angle continuation gives
\(N(0)=\tfrac n2(F_0(g)+F_0(k(\pi)g))\), since \(k(0)=1\).
The two terms are the two angles at the ends of the open cell for the
specified rotation lift and ordinary Lebesgue measure on the root coordinate.

The starting rank-one integral is in [Kazhdan and Patterson, *Metaplectic forms*](https://www.numdam.org/item/PMIHES_1984__59__35_0/).
