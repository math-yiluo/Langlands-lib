# Signed conjugation on the connected terminal quotient

Let $\theta$ be the automorphism of the subgroup $H$ given by conjugation
by the outside involution. Write $\tau=\theta^*$ for pullback and $T_k$
for the connected terminal quotient in removed-root degree $k$.
For terminal data with the induced involution of the ordered roots,
`conjugationIso` gives a natural isomorphism
$$
T_k(\tau A)\simeq \tau(T_k A).
$$
This is the signed construction of AGIKMS, Appendix B, §§B.4–B.5,
applied to the identity map on the underlying coefficient space from
$\tau A$ to $A$. The map intertwines the actions after conjugation.
The reverse identity has the same property since $\theta^2=1$.
The corresponding signed terminal maps are inverse by
`terminalTwist_terminalTwist`, using that the permutation of roots
also squares to the identity. Their naturality follows from
`terminalMap_terminalTwist`.

For a full representation, the outside involution acts on the
restriction by a map to its conjugate, `toConjugate`.
`conjugationIso_component` shows that applying $T_k$ to this map and
then applying the displayed isomorphism gives the outside action of
the full terminal model. The proof applies the same naturality square
with the identity on the target side.
