# Lifting the twist and recognizing rational orbits

`Langlands.Ngo.Counting.twistPartition` proves `TwistPartitionStatement`.
It gives the Frobenius calculation in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Lemma 8.2.6 and the subdivision in the proof of
Proposition 8.2.5, pp. 144–145. The transporter convention is that of
§1.5.1, p. 14. Write \(I=G_x\) and \(R=G^\sigma\).

## Every lift is an ambient coboundary

For an object \((m,p)\), let \(j\in I\) be any lift of \(p\) under
\(\varphi\). The map \(D\) to \(G/K\) intertwines Frobenius and the action
of \(I\) through \(\varphi\), so \(p\cdot\tau(m)=m\) implies that \(D(m)\)
is fixed by \(j\sigma\). By `Langlands.TwistedCoset.descent` and the Lang
hypothesis on \(K\), this coset has a representative \(b\) satisfying
\(j\sigma(b)=b\). Thus \(a=b^{-1}\) satisfies \(a^{-1}\sigma(a)=j\).
This step needs only the equivariant map \(D\), with no bijectivity assumption.

## Twisted conjugacy detects the rational orbit

Suppose \(h\varphi(j)s(h)^{-1}=\varphi(k)\) for \(j,k\in I\). Lift \(h\)
to \(d\in I\) and set \(l=dj\sigma(d)^{-1}\). Equivariance puts
\(l^{-1}k\) in \(\ker\varphi\). Solve \(l^{-1}k\sigma(z)=z\) there by the
kernel Lang hypothesis. Commutativity in \(I\) gives
\[
  (zd)j\sigma(zd)^{-1}=zl\sigma(z)^{-1}=lz\sigma(z)^{-1}=k.
\]
Conversely a twisted conjugacy in \(I\) projects to one in \(P\).

For \(j=a^{-1}\sigma(a)\) and \(k=b^{-1}\sigma(b)\), any \(d\in I\) with
\(dj\sigma(d)^{-1}=k\) gives \(r=bda^{-1}\in R\), since
\(\sigma(r)=bk\sigma(d)j^{-1}a^{-1}=r\). It carries \(a\cdot x\) to
\(b\cdot x\). Conversely such an \(r\in R\) gives \(d=b^{-1}ra\in I\)
and recovers the conjugacy.

Choose a lift of \(p\) by surjectivity and use the first step to obtain
its transporter \(a\). For each supplied representative \(g_c\), apply the
two equivalences with \(b=g_c\) and \(k=j_c\). Membership in `twistClass`
for \(\varphi(j_c)\) is now exactly the condition that \(a\cdot x\) and
\(g_c\cdot x\) lie in the same \(R\)-orbit. The representative hypothesis
gives a unique such \(c\) for this object. Some indices may have no objects.
The argument concerns a single automorphism and leaves the comparison with
continuous Galois cohomology separate.
