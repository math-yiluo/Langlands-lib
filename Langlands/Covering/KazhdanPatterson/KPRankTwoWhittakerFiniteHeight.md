# Local Iwasawa heights at finite places

The parameter of the finite sections in Kazhdan–Patterson, *Metaplectic forms*, §II.3 is the twist by the ratio of the two diagonal absolute values to the power $z/2$. This module identifies the corresponding factor in the adelic flat family.

The local level projects to integral matrices at every finite place. This follows from the principal congruence condition on the exceptional set and from the definition of the lifted level elsewhere. The embedding of any such matrix has trivial infinite component and standard integral finite component.

`kpLocalHeightCharacter_kpRankTwoRootDirection` computes the height of $tuk$ with diagonal projection of $t$, lifted upper unipotent $u$ and integral projection of $k$. The latter two factors give Iwasawa diagonal one. The entries of the diagonal factor give one-place ideles whose norms are the corresponding completion norms. Subtracting their logarithms in the trace-zero direction yields the stated twist.

`exists_kpRankTwoWhittakerIwasawa` uses adelic Iwasawa decomposition at the embedded element. Evaluation at the chosen tame place produces an integral matrix with a lift in the level. Removing the diagonal of the upper triangular factor gives an upper unipotent matrix with its canonical lift. Dividing the original element on the right by these lifts leaves a torus preimage, with no choice of splitting over the torus required.
