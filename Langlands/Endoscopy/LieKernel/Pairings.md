# Matching invariant pairings for a Levi triple

For a [Levi triple](../Nonstandard/Triple.md) over a characteristic-zero nonarchimedean local field, `NonstandardPairingsStatement` asks for two symmetric nondegenerate invariant forms $P,Q$ on the rational Lie algebras. Take rational vectors $v,w$ with simultaneous geometric torus coordinates $U,V$ under one conjugator, and rational vectors $v',w'$ with coordinates $jU,jV$ under one conjugator on the other side. Here $j$ denotes `T.lieMap`. The required equality is
$$
Q(v',w')=P(v,w).
$$
The forms must work simultaneously for all these choices. No regularity of the four vectors is required. In particular any [identification of regular centralizers](../Nonstandard/TripleTransfer.md) then gives an isometry, since the identification uses the same conjugators for every centralizer direction.

## Origin

The ordinary endoscopic analogue appears in J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), proof of Lemma 3.2, last display on p. 163. A matching regular pair $(Y,X)$ determines a toral isomorphism $\theta_{Y,X}$. For all $Z,Z'\in\mathfrak t_Y(F)$ the forms satisfy
$$
\langle Z,Z'\rangle_{\mathfrak h}
=\langle\theta_{Y,X}(Z),\theta_{Y,X}(Z')\rangle_{\mathfrak g}.
$$

For a Levi triple we adapt this identity by applying the nonstandard toral map $j$ to both geometric coordinates $U,V$. The map comes from the rational cocharacter isomorphism $j_*$ in Waldspurger, *L’endoscopie tordue n’est pas si tordue* (2006 manuscript), §1.7, pp. 13–15, especially p. 14.

The algebraic reason for expecting such forms is that $j$ intertwines the Weyl and Galois actions. One can seek a rational positive definite invariant form on the cocharacter space by averaging and transport it along $j$ before passing to the local field. Extension from the Cartans to invariant nondegenerate forms on both Lie algebras is part of the mathematical content of the assertion.

## Sources

- 1997 article, `waldspurger-1997-le-lemme-fondamental-implique-le-transfert`, SHA-256 `a3f4cec3908ab9bb74c8f9c4988091700951568daf279c9f1549222406dbba21`.
- 2006 manuscript, `waldspurger-endoscopie-tordue-2006-manuscript`, SHA-256 `5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`.
