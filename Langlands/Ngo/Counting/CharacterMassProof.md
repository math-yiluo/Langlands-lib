# The Galois character in the local mass formula

`Langlands.Ngo.Counting.characterMass` proves [the local character mass statement](CharacterMass.md). It gives the point and measure calculation in Ngô, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), Publ. Math. IHÉS 111 (2010), Proposition 8.2.5 and Lemma 8.2.6, pp. 144–146. It takes the Frobenius comparison of Lemma 8.2.4 (p. 143) as a hypothesis, along with the stated orbit, integral model, finiteness and measure data. The characters here have values in $\mathbb C^\times$.

## Comparing the stabilizers

The isomorphism $b:R\simeq G_y$ makes the loop stabilizer commutative. By [`inertiaTransport`](InertiaTransportProof.md), every rational point in $Bx$ has an inertia-fixed transporter. Applying $J$ sends that transporter to one in $G$ from $y=f(x)$ to the corresponding endpoint. The reverse orbit implication is a hypothesis. The same theorem compares conjugation on the rational stabilizers via $E$. Its restriction of $E^{-1}$ to $T=(G^\sigma)_y$ agrees with the given $\iota$ on underlying elements. These facts supply the orbit and conjugation hypotheses of [`localMass`](LocalMassProof.md), giving finiteness of the twisted groupoid and a mass formula for compatible weights.

## From a twist to a kernel element

Fix an object $z=(m,p)$ with $p\tau(m)=m$. Lift $p$ to $c\in G_y$ under $\varphi$. The first conclusion of [`twistPartition`](TwistPartitionProof.md) gives $g^{-1}\sigma(g)=c$. Here $\sigma$ plays the role of geometric Frobenius. If $r$ is the corrected coset representative satisfying $c\sigma(r)=r$ on p. 145, the transporter convention of §1.5.1 (p. 14) uses $g=r^{-1}$. Thus
$$
\theta(gy)=\sigma(g)y=gcy=gy.
$$
Lift $gy$ through $f$ and use the reverse orbit implication to write its rational preimage as $dx$. The class $k$ of $\gamma\mapsto d^{-1}\gamma(d)$ lies in `Kernel B x` since $d$ itself witnesses equivalence to the trivial cocycle in $B$. Applying [`transporterClass`](TransporterClassProof.md) to $d$ and $g$ identifies the underlying coinvariant of $e(\alpha_*k)$ with $[\varphi(c)]=[p]$.

Consequently $[p]$ belongs to the torsion subgroup of $P_s$. The helper `intrinsicClass` uses $[p]$ itself as the value of $\mathrm{cl}(z)$ in this subgroup. An arrow labelled by $h$ changes $p$ to $hp\,s(h)^{-1}$, whose class is still $[p]$ because $[s(h)]=[h]$ and $P_s$ is commutative. This gives an invariant weight, and equality of underlying coinvariants gives $e(\alpha_*k)=\mathrm{cl}(z)$ in the torsion subgroup.

## Matching both weights

Use [`coinvariantExtension`](../../GroupTheory/CoinvariantExtension.md) with the supplied finitely generated quotient to extend $\kappa\circ e^{-1}$ from torsion to a character $\chi$ of $P_s$. Its pullback $\chi'$ to $P$ is $s$-invariant. On every object, $\chi'(p)=\kappa(e^{-1}(\mathrm{cl}(z)))$. For every pair of corresponding transporters $d,g$ as above, `transporterClass` also gives
$$
\chi'(\varphi(g^{-1}\sigma(g)))=\kappa(\alpha_*\operatorname{inv}(d)).
$$
Thus only the restriction of $\chi$ to torsion matters on either side. Applying `localMass` with these weights and the unit test gives
$$
\sum_{[z]}\frac{\kappa(e^{-1}(\mathrm{cl}(z)))}{|\operatorname{Aut}(z)|}
=\operatorname{vol}_{dt}(N)\,O_x^{\kappa\circ\alpha_*}(\mathbf 1_U).
$$
Here $dg(K)=1$ as in §1.7 (p. 16), and the volume factor is that of $N=\ker(\varphi|_T)$, corresponding to $J'_a(\mathcal O_v)$ on p. 146.
