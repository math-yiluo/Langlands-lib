# Stabilizer Haar measure in linear centralizer coordinates

`Langlands.Endoscopy.Tempered.StabilizerFrameStatement` supplies a
measure calculation for the comparison of regular orbital terms in
[AGIKMS v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4, pp. 188–189.
It is a derived change of variables result. It works at a single orbit
point and requires no nilpotence assumption.

Let $F$ be a complete ultrametrically normed nonarchimedean local field
of characteristic zero. Let $G$ be a topological group acting on a
normed $F$-space $Y$. Give $G$ a Borel measure $\mu$ and fix an
`OrbitTerm` $T$ with point $x$, stabilizer $H$ and quotient measure $\nu$.
Let $R$ be a complete finite dimensional normed $F$-algebra. Suppose
$i:Y\to R$ is a continuous linear embedding, $\rho:G\to R$ is a monoid
homomorphism and $e:Y\dashrightarrow G$ is a homeomorphism between open
sets taking zero to the identity. Assume
$$
\rho(e(z))=\exp(i(z))\quad(z\in\operatorname{source}(e)),\qquad
i(g\cdot x)=\rho(g)i(x)\rho(g^{-1})\quad(g\in G).
$$
Take a finite dimensional ultrametric normed $F$-space $B$ with additive
Haar measure $db$. Let $C:B\to Y$ be continuous linear and injective,
with image exactly the set of $z$ for which $i(z)$ commutes with $i(x)$.

Then there is $r>0$ such that `T.FrameMass e C db r` holds. This means
there is a two-sided Haar measure $dh$ on $H$ compatible with $\mu,\nu$
for which every compact open $S$ in a sufficiently small neighborhood
of zero satisfies
$$
dh\big(\{h\in H:h\in e(C(S))\}\big)=r\,db(S).
$$
For every linear automorphism $L$ of $B$ the same assertion holds for
$C\circ L$ with coefficient $r\,|\det L|_F$. Here the absolute value is
the additive Haar modulus `dilationRadius`, and the volume identities in
`FrameMass` are read in $\mathbb C$.
