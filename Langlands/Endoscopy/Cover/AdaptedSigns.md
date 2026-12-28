# Signed transport for adapted simple roots

`AdaptedSignsStatement` isolates the signed action in Kaletha,
*Covers of reductive groups and functoriality*,
[arXiv:2209.14357v2](https://arxiv.org/abs/2209.14357v2), §3.1,
(3.1.1) and the proof of Lemma 3.1.2, pp. 45–46. The formulation uses
root parametrizations in matrices and works over an abstract group $W$
mapping to the group $\Gamma$ of the lattice action.

Take `DualTits.TwistData` for an ambient reduced pairing $P$ with finitely
many roots and a family $Z$ satisfying `IsWeakChevalley` for its simple
lifts. Put $m(w)=n(\omega_w)s(w)$. The first assertion says that
conjugation by $m(w)$ carries $Z_k$ to $Z_{\delta(q(w))k}$ up to
inversion. Here $\delta$ is the action on the pairing specified in the
twist data.

Let $R$ be a second root pairing with the same cocharacter lattice and
base $a$. Its simple coroots are permuted by the lattice action through
$\pi$. Take simple root homomorphisms $U_i$ for the same dual torus
with weights $R^\vee_i$. `IsAdaptedAtOne` asks that each such weight be
an ambient coroot $P^\vee_k$ and that $U_i(1)$ be $Z_k$ or its inverse.
This expresses the sign choice at parameter one, since $U_i(-1)=U_i(1)^{-1}$.
The statement then gives

$$
m(w)U_{\pi(w)^{-1}i}(1)m(w)^{-1} \in \{U_i(1),U_i(1)^{-1}\}.
$$

For a second family of root homomorphisms of the same weights, adaptation
is equivalent to the existence of signs $d_i$ with
$U'_i(r)=U_i(d_i r)$ for every parameter. This criterion allows another
choice of signed representatives $Z'$ for the ambient system. The
proposition concerns given root homomorphisms and assumes the initial
adaptation. It supplies the unit point hypothesis and the form of the
rescalings in `EndoscopicLabelStatement`.
