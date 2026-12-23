# Matching invariant pairings for a Levi triple

For a [Levi triple](../Nonstandard/Triple.md) over a characteristic-zero nonarchimedean local field, `NonstandardPairingsStatement` asks for two symmetric nondegenerate invariant forms $P,Q$ on the rational Lie algebras. Take rational vectors $v,w$ with simultaneous geometric torus coordinates $U,V$ under one conjugator, and rational vectors $v',w'$ with coordinates $jU,jV$ under one conjugator on the other side. Here $j$ denotes `T.lieMap`. The required equality is
$$
Q(v',w')=P(v,w).
$$
The forms must work simultaneously for all these choices. No regularity of the four vectors is required. In particular any [identification of regular centralizers](../Nonstandard/TripleTransfer.md) then gives an isometry, since the identification uses the same conjugators for every centralizer direction.

## Origin

The toral map is that of J.-L. Waldspurger, *L’endoscopie tordue n’est pas si tordue* (2006 manuscript), §1.7 pp. 13–15. The compatibility condition adapts the matching of forms in *Le lemme fondamental implique le transfert* (1997), §2.5 p. 162. The algebraic reason for expecting such forms is that $j$ intertwines the Weyl and Galois actions. One can seek a rational positive definite invariant form on the cocharacter space by averaging and transport it along $j$ before passing to the local field. Extension from the Cartans to invariant nondegenerate forms on both Lie algebras is part of the mathematical content of the assertion.
