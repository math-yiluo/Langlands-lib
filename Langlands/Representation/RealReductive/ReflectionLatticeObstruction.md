# The lattice obstruction to a real reflection

Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability for
real groups* (1983), §2.10, printed p. 2.23, computes the obstruction to
realizing an imaginary noncompact reflection by a real point. Section 3.7,
equation (3.7.5), gives the requisite nonzero lattice class for the singular
coroots of the transformed inducing data.

`RealReductiveGroup.HasReflectionLatticeObstruction` expresses the geometric
input in a matrix algebra. Complex conjugation acts on the complexification
of the ambient real algebra. The input supplies a complex subgroup containing
the image of the full real group under consideration and a complex
representative of the reflection. The centralizer of the Cartan Lie algebra
in the complex subgroup is given by an exponential chart with kernel \(j(\Lambda)\).
For complex conjugation \(F\) on the chart and the Galois action \(s\) on the
cocharacter lattice, the period convention gives \(Fj(k)=-j(sk)\). The
representative's cocycle is the exponential of \(j(a)/2\) for an
anti-invariant lattice element \(a\) whose class in
\(\Lambda^{-s}/(1-s)\Lambda\) is nonzero. The chart and the identification
of the cocycle with the half-period are hypotheses.

`RealReductiveGroup.not_isRealizedReflection_of_hasReflectionLatticeObstruction`
proves that such a reflection has no representative in the full real group.
If the real point \(u\) and complex point \(n\) act by the same reflection,
\(t=u^{-1}n\) belongs to the centralizer and
\(t^{-1}\overline t=n^{-1}\overline n\). Lift \(t\) to \(z\) in the
exponential chart. The equality of cocycles gives
\(j(a)/2-(Fz-z)=j(k)\) for some \(k\) in the period lattice. Applying
\(1+F\) gives \(j(a)=j(k-sk)\), and injectivity of \(j\) contradicts
the lattice hypothesis.
