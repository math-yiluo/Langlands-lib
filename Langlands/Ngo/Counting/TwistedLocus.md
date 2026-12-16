# Rational cosets and transformations of twisted points

`Langlands.Ngo.Counting.TwistedLocusStatement` gives the point and arrow calculation in the proof of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 8.2.5, pp. 144–146, especially p. 145.

Use \(G\) for the geometric local group, \(\sigma\) for Frobenius, \(K\) for the integral subgroup, \(x\) for the base point and \(U\) for the \(K\)-stable integral set. The geometric point identification \(D\) takes \(M\) bijectively to the locus of \(gK\) where \(g^{-1}\cdot x\in U\). The surjection \(\varphi:G_x\to P\) to a commutative group models passage to the local Picard quotient by the integral kernel. Frobenius on the stabilizer must induce \(s\) on \(P\). Under \(D\), the permutation \(\tau\) acts by Frobenius on cosets and \(\varphi(a)\) acts by left multiplication by \(a\).

Assume that \(k\sigma(d)=d\) is solvable for \(d\) in the same subgroup as \(k\), both for \(K\) and for \(\ker\varphi\). Take a central \(j\in G_x\) with \(j\sigma(b)=b\). The statement constructs

* the isomorphism \(e\) from \((G^\sigma)_x\) to \((G^\sigma)_{b^{-1}\cdot x}\) by conjugation by \(b^{-1}\),
* the map \(\rho\) from this latter group into \(P\) with \(\rho(e(a))=\varphi(a)\), using `includeStabilizer` to regard \(a\) as a geometric element,
* the bijection \(q\) from the solutions of \(\varphi(j)\cdot\tau(m)=m\) to the integral locus for \(b^{-1}\cdot x\) in \(G^\sigma/(G^\sigma\cap K)\). Translation by \(b\) on cosets carries \(q(m)\) to \(D(m)\).

The image of \(\rho\) is exactly the group of \(h\) with \(h\varphi(j)s(h)^{-1}=\varphi(j)\). For each element \(a\) of the transported rational stabilizer, \(\rho(a)\) takes \(m\) to \(n\) precisely when \(a\) takes \(q(m)\) to \(q(n)\). These are the transformation conditions used in `FixedMassStatement`. The geometric identification, Lang hypotheses and existence of a trivialization for the relevant twists remain inputs.
