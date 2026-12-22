# Equivariance of continuous maps of Fréchet representations

Let \(\pi,\tau\) be Fréchet representations of a real reductive group
\(G\) and \(T\) a continuous complex-linear map between their spaces.
`IntertwinesLieFrechet` requires that for every Lie algebra element
\(X\) and every source vector \(v\), the derivative \(d\pi(X)v\)
exists and \(T d\pi(X)v\) is the derivative of \(Tv\) under \(\tau\).
This is a condition on the full source space.

`IntertwinesLieFrechet.exp` proves that \(T\) intertwines every
exponential. Write \(u(t)=\exp(tX)\). For a continuous complex-linear
functional \(L\) on the target, consider
\[
  f(t)=L\!\left(\tau(u(t)^{-1}) T\pi(u(t))v\right).
\]
At \(s\), put \(w=\pi(u(s))v\). The difference quotient of \(f\) at
increment \(t\) is obtained by applying \(L\tau(u(s+t)^{-1})\) to
\[
  t^{-1}\big(T\pi(u(t))w-\tau(u(t))Tw\big).
\]
The latter expression tends to zero by subtraction of the two Lie
derivative limits and continuity of \(T\). Joint continuity of the
target action proves that \(f'\) vanishes. Comparing \(f(1)\) and
\(f(0)\) and using separation by the continuous dual proves the claim.

`IntertwinesLieFrechet.equivariant` assumes in addition that \(T\)
intertwines the maximal compact subgroup and deduces equivariance for
all of \(G\). It applies the Cartan decomposition
`GlobalizationGroupLaw.exp_polarPart_mul`, so the argument also covers
disconnected groups. This is a direct integration argument using the
one-parameter subgroup law and the Fréchet derivative definitions.
