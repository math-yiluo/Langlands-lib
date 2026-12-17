# From continuous cohomology to component characters

Let \(k\) be finite, \(G/k\) a commutative group scheme locally of
finite type, \(P=G(\bar k)\) and \(c:P\to B=\pi_0(G_{\bar k})\)
the component homomorphism. Suppose \(B\) is finitely generated.
Write \(\sigma\) for geometric Frobenius. This module states the
character comparison used in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §§8.1.3–6 and 8.1.11–12, pp. 136–139.

`PointCharacterStatement` gives smoothness of the discrete Galois
module \(P\) and finiteness of \(H^1(k,P)\), computed by continuous
cohomology. For any abelian coefficient group \(D\), every character
\(\kappa:H^1(k,P)\to D\) has a finite-order lift \(\chi:B\to D\)
of finite image. The condition `IsComponentLift` means
\[
 \chi(c(\sigma p))=\chi(c(p)),\qquad
 \chi(c(z(\sigma)))=\kappa([z])
\]
for every geometric point \(p\) and continuous one-cocycle \(z\).
If \(G\) is quasi-compact, the lift is unique even among all lifts.
In the other direction, any invariant \(\chi\) determines a unique
\(\kappa\), without a finite-order restriction on \(\chi\).

The comparison comes from evaluation at \(\sigma\), which identifies
continuous \(H^1\) with the torsion subgroup of \(P_\sigma\), the
coinvariants. Lang surjectivity on the neutral points identifies
\(P_\sigma\) with \(B_\sigma\). This last group is finitely generated,
so its torsion is finite and splits off. Extending by the trivial
character on a complement gives the finite-order lift. If \(G\) is
quasi-compact then \(B\) is finite, so the torsion already exhausts
the coinvariants. Restriction to torsion always gives the reverse
map. The module records these consequences as a proposition.
