# Partition of the twisted objects by rational classes

`Langlands.Ngo.Counting.TwistPartitionStatement` extracts the Frobenius calculation from Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 8.2.6 and the following subdivision on pp. 144–145. It uses the transporter convention of §1.5.1, p. 14.

Let \(x\) have commutative stabilizer \(I\) in \(G\). Assume an automorphism \(\sigma\) of \(G\) preserves the integral subgroup \(K\) and carries \(I\) into itself. Let \(\varphi:I\to P\) be a surjection onto a commutative group, equivariant for \(\sigma\) and the automorphism \(s\) of \(P\). Assume that \(k\sigma(d)=d\) is solvable in \(K\) for every \(k\in K\), and likewise in \(\ker\varphi\). A \(P\)-set \(M\) with compatible permutation \(\tau\) has a map to \(G/K\) respecting Frobenius and the \(I\)-action through \(\varphi\).

For every twisted object \((m,p)\) with \(p\cdot\tau(m)=m\), **every** lift \(j\in I\) of \(p\) has the form \(a^{-1}\sigma(a)\) in \(G\). Indeed, the image of \(m\) is fixed by \(j\sigma\), so Lang adjustment in \(K\) gives a representative \(b\) with \(j\sigma(b)=b\). Here the transporter is \(a=b^{-1}\).

Suppose a family \(g_c\) has \(j_c=g_c^{-1}\sigma(g_c)\in I\), and every \(a\) with \(a^{-1}\sigma(a)\in I\) gives a point \(a\cdot x\) in the \(G^\sigma\)-orbit of exactly one \(g_c\cdot x\). Then each object belongs to `twistClass` for exactly one \(\varphi(j_c)\). The Lang equation in the kernel allows a twisted conjugacy in \(P\) to be lifted to \(I\). Empty parts are allowed.

This gives the partition condition in `OrbitalMassStatement` once the rational representatives are identified. Relating these Frobenius classes to continuous Galois cohomology and the associated character pairing requires additional comparison theorems.
