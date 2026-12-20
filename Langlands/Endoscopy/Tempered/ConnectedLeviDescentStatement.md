# Descent of the paired action to connected Levi classes

`ConnectedLeviDescentStatement` isolates the algebra on the inducing spaces in the connected convention of AGIKMS Remark D.2.2. The full Levi is $M$ and its open normal subgroup $L$ has finite index. Either $L=M$, or there is a character equal to $1$ on $L$ and $-1$ off $L$, and an involution outside $L$. In the latter case the character has kernel $L$ and the involution represents the other coset.

The family $\pi_b$ consists of irreducible admissible complex representations of $M$, indexed by occurrences. `PacketRestriction` specifies the earlier classification input on $L$. The irreducible admissible models $C_d$ are pairwise inequivalent. They exhaust all irreducible subrepresentations of the restrictions in the same carrier universe, and each has a nonzero map into some restriction. There is no choice of summands in these hypotheses.

Let $w$ be the automorphism of $M$ coming from the lift, restricting to $W$ on $L$. Use the full paired extensions $A_b:\pi_b\circ w^{-1}\simeq\pi_b$. `PairedTwists` requires the following normalization compatibility. If the restriction of $\pi_b$ contains some $W$-fixed class, any **full** equivalence $e:\pi_b\simeq\chi\otimes\pi_c$ for $\chi$ trivial on $L$ satisfies $e A_b=A_c e$ on vectors. For index two this tests the trivial and determinant characters. It concerns the entire paired map, so a change of sign of one factor of that map may be compensated by a change of sign of the other. The compatibility is an earlier choice-of-extension input. This statement does not deduce it from the twisted endoscopic normalization.

`Branches` gives an actual finite direct sum of $C_d$ for every restricted representation. The labels cover every $d$ and retain the occurrences. For every fixed $d$ it supplies one $B_d:C_d\circ W^{-1}\simeq C_d$ such that $A_b f=f B_d$ for every $L$-intertwiner $f:C_d\to\pi_b|_L$. Thus projection after $A_b$ on an included copy gives $B_d$. For a moved class the projected diagonal is zero. No stability of a chosen splitting under the paired actions is required as input.

This is a derived restriction criterion. Finite restriction gives the summands. In index two a connected intertwiner splits into ordinary and determinant-twisted parts, which explains the two full comparisons. A nonzero diagonal on a moved irreducible would identify it with its Weyl translate.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv v3, Remark 1.6.2 pp. 22–23, the paired extension on p. 30 and §D.2 pp. 181–182 including Remark D.2.2, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
