# Simultaneous expansions on a common character lattice

`RationalRootExpansionStatement` supplies the two expansions behind the comparison of root forms in Appendix D.3 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin (arXiv:2410.13504v3, pp. 185 and 187). It combines the pairing on opposite root lines with descent from a geometric span, using the character identification to index both forms on a prescribed lattice.

Let $K/F$ be Galois of characteristic zero and $R$ a finite Galois-stable set of nonzero characters closed under negation. Take a `RationalRootSpace ρ R W` with $W$ finite dimensional over $F$. Then $\dim_F W=|R|$. The bracket form $Q$ and the restriction $q$ of half the diagonal of the geometric pairing both exist uniquely over $F$. The half squared coroot lengths on $R$ admit a unit-valued extension $b$ to the common character lattice.

There are even equivariant units $c_\alpha$ and separating equivariant $F$-linear coordinates $P_\alpha:W\to K$ on $R$. For any $Q,q,b$ satisfying those three intrinsic specifications, $b$ is even and equivariant on $R$, and after extending the values to $K$,
$$
 2Q(v)=\sum_{\alpha\in R} c_\alpha P_\alpha(v)P_{-\alpha}(v),\qquad
 2q(v)=\sum_{\alpha\in R} c_\alpha b_\alpha P_\alpha(v)P_{-\alpha}(v).
$$
The values of the unit functions and the coordinates outside $R$ play no role. The result assumes the geometric and rational data in `RationalRootSpace`, including the spanning property.
