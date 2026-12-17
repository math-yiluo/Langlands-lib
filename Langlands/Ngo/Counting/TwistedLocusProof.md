# From twisted geometric points to rational cosets

`Langlands.Ngo.Counting.twistedLocus` proves `TwistedLocusStatement`.
This is the point and arrow comparison in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, proof of Proposition 8.2.5, pp. 144–145. Write
\(R=G^\sigma\), \(L=R\cap K\) and \(I=G_x\). The element \(j\in I\) commutes
with every element of \(I\), and the given \(b\) satisfies \(j\sigma(b)=b\).
They play the roles of \(j_\xi,g_\xi\) on p. 145.

## The fixed locus

The given bijection \(D\) identifies \(M\) with the geometric locus of cosets
\(gK\) satisfying \(g^{-1}\cdot x\in U\). By the two equivariance hypotheses,
\(D\) takes \(m\mapsto\varphi(j)\cdot\tau(m)\) to \(gK\mapsto j\sigma(g)K\).
The proof restricts \(D\) to the fixed sets. In particular, a preimage of a
fixed coset is fixed by injectivity of \(D\).

By `Langlands.TwistedCoset.descent`, the Lang hypothesis on \(K\) gives a
bijection from the rational locus in \(R/L\) for \(b^{-1}\cdot x\) to this
fixed geometric locus by \(rL\mapsto brK\). Composing the restricted \(D\)
with its inverse gives the required \(q\). Thus translating \(q(m)\) by
\(b\) recovers \(D(m)\).

## Stabilizers and arrow labels

The same descent theorem gives the isomorphism
\(e:R_x\to R_{b^{-1}\cdot x}\) by \(a\mapsto b^{-1}ab\).
Define \(\rho\) by applying \(e^{-1}\), forgetting rationality and applying
\(\varphi\). Equivariance ensures that every element in the image is fixed
by \(s\). Conversely, given \(s(h)=h\), lift \(h\) to \(a\in I\). Then
\(a^{-1}\sigma(a)\in\ker\varphi\). Solve
\(a^{-1}\sigma(a)\sigma(z)=z\) in that kernel by the second Lang hypothesis.
Now \(az\in R_x\) and \(\rho(e(az))=h\). Since \(P\) is commutative,
\(s(h)=h\) is equivalent to \(h\varphi(j)s(h)^{-1}=\varphi(j)\).

For \(a\in R_x\), translation by \(b\) takes the action of \(e(a)\) on
rational cosets to that of \(a\) on geometric cosets. Its injectivity on
all of \(R/L\), together with equivariance and injectivity of \(D\), gives
\[
  \rho(e(a))\cdot m=n \quad\Longleftrightarrow\quad e(a)\cdot q(m)=q(n).
\]
Surjectivity of \(e\) gives this for every acting element. The direction
follows the arrow convention \(m'=h\cdot m\) on p. 144. In the description
of \(\mathcal O_\xi\) on p. 145 the equation for a coset arrow reads
\(g'=h\cdot g'_1\) instead, so its label corresponds to the inverse of
the label used here.
