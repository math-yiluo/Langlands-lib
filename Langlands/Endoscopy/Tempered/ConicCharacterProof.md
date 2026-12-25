# Vanishing by translation on a spanning orbit

`Langlands.Endoscopy.Tempered.conicCharacter` proves
`ConicCharacterStatement`. Fix a nonzero vector \(v\) of the irreducible
representation. Smoothness gives an open subgroup \(J\) fixing \(v\).
Continuity at zero and \(e(0)=1\) allow us to choose a compact open
additive subgroup \(W\) in the chart source with \(e(W)\subset J\).

Given \(C,M\), apply `conicTranslation` with this \(W\). For all large
\(n\) and every coset under consideration, the resulting pair \(\phi,b\)
satisfies the chart relation and \(T\phi(y)=c\,1_{x+M}(a_n y)\) for some
nonzero \(c\). For each \(g\), some \(k\in e(W)\) gives \(t=gkg^{-1}\)
such that \(b(jt)=r b(j)\) for all \(j\), with \(r\ne1\).

`ConicCharacter.integrated_zero` shows that \(\pi_\mu(b)\) vanishes.
Indeed \(t\) and \(t^{-1}\) fix \(\pi(g)v\). By right invariance of
\(\mu\), right translation of the test by \(t\) acts on the input vector
by \(\pi(t^{-1})\). Hence \(\pi_\mu(b)\pi(g)v\) equals \(r\) times
itself, so is zero. These orbit vectors span by irreducibility.

The finite-rank trace of the zero operator is zero. Using the hypothesis
on \(Q\), the same trace equals \(Q(T\phi)=c\,R_n(1_{x+M})\). Cancelling
\(c\) proves the assertion.
