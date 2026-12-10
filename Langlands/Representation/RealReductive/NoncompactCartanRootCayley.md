# Cayley rotations of a noncompact imaginary root plane

Let \(T,U,V\) be a normalized noncompact imaginary root plane from
`CompactCartanRootPlane`, with \(\operatorname{Im}\alpha(T)=1\) and
\([U,V]=T\). The Cartan action gives \([T,U]=-V\) and \([T,V]=U\).
In the complexification this gives \([iU,T]=iV\) and
\([iU,iV]=-T\). `noncompactRootRotation` is the ambient unit
\(r(t)=\exp(tiU)\) defined using `complexExp`. It lies in the
complex hull and satisfies \(r(s+t)=r(s)r(t)\) because the
Lie algebra elements on the same line commute.

`normalizedNoncompactCartanRootPlane_expAd` computes the adjoint
action on a Cartan vector \(Z\). With \(a=\operatorname{Im}\alpha(Z)\),
the vector \(Z-aT\) commutes with \(iU\), so
\[
\exp(t\operatorname{ad}(iU))Z
= Z-aT+a\bigl(\cos(t)T+\sin(t)iV\bigr).
\]
The proof transports the exponential series for an adjoint
endomorphism to a matrix algebra. Evaluation on an eigenvector
reduces the series to the scalar exponential of its eigenvalue.
For a plane with \([X,Y]=Z'\) and \([X,Z']=-Y\), the vectors
\(Y-iZ'\) and \(Y+iZ'\) have eigenvalues \(i\) and \(-i\).
Adding their exponentials gives the rotation formula. In particular
the quarter-turn sends \(T\) to \(iV\), and the half-turn sends a
Cartan vector \(Z\) to \(Z-2aT\).

`normalizedNoncompactCartanRootPlane_conjugationCocycle` computes
the right conjugation cocycle \(r(\pi)^{-1}\sigma(r(\pi))\), where
\(\sigma\) is coefficient conjugation. Conjugation sends \(r(\pi)\)
to \(r(\pi)^{-1}\), so the cocycle equals \(\exp(-2\pi iU)\).
To identify this with \(\exp(2\pi T)\), put \(X=\pi iV/2\) and
\(Y=2\pi T\). The same rotation formula gives
\(\exp(\operatorname{ad} X)Y=-2\pi iU\) and
\(\exp(\operatorname{ad} Y)X=X\). The latter implies that
\(\exp(X)\) and \(\exp(Y)\) commute. The former then gives
\(\exp(-2\pi iU)=\exp(X)\exp(Y)\exp(X)^{-1}=\exp(Y)\).

These are rank-one identities for the Cayley transform and the
reflection cocycle in Shelstad, *Orbital integrals, endoscopic groups
and L-indistinguishability for real groups* (1983), §§2.10 and 3.7,
printed pp. 2.23 and 3.19–3.22. The cocycle here is expressed as
an ambient exponential. Identifying this exponential with the value
of an algebraic coroot uses the cocharacter of the Cartan torus.
