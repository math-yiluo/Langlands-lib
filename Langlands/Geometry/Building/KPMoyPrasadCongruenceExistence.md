# Existence and uniqueness of the congruence comparison

`MoyPrasadCongruenceExistenceStatement` states the existence and uniqueness
of the specified Moy–Prasad comparison under alternative (2) of KP §13.5.
At both fields the statement demands a surjective homomorphism with the
depth-\(s\) subgroup as its kernel. Uniqueness ranges over every
homomorphism that satisfies the corresponding specification.

`UnramifiedMoyPrasadCongruenceExistenceStatement` requires that the
data of the congruence construction exist for every pair of smooth
models \(N\) and \(M\) with the stated integral points at \(r_0\) and
\(s-n\), respectively. Here \(r=r_0+n\) with \(0\le r_0<1\), \(n\ge1\)
and \(r\le s\le r_0+2n\). The unique comparison therefore has the
same value for every such choice of models. KP Proposition 8.5.16
identifies the congruence subgroups at level \(n\). The Lie lattices
come from the corresponding smooth congruence models by KP
Lemma A.5.13(4) and Corollary 2.10.11. The bounds on \(s\) give the
containment needed to project the level-\((n,2n)\) comparison to the
depth quotient in Proposition A.5.19.

`IsUnramifiedMoyPrasadCompatible` compares a homomorphism over \(F\)
with one over \(K\) computed in a specified apartment lift. It requires
that extension of rational points and `GenericLie.baseChangeMap` take
the depth groups and lattices at all depths into their counterparts.
The square says that if the map over \(F\) takes \(g\) to the class of
\(X\), then the map over \(K\) takes \(g_K\) to the class of \(X_K\).
`IsBaseMoyPrasadCongruenceHom` specializes this predicate to the
congruence comparison for `P.unramifiedApartmentLift`.

`BaseMoyPrasadCongruenceExistenceStatement` uses the groups
`P.minimalCongruentMoyPrasad` and the lattices `P.moyPrasadLie`.
The explicit argument `MoyPrasadModelStatement` supplies the smooth
models over the integers of \(F\) of KP §9.8.2 and Proposition 9.8.3(2).
The statement identifies their base-changed lattices with
`moyPrasadDepthLie` at each depth in the chosen lift. This makes the
compatibility square the one in
`MinimalCongruentMoyPrasadUnramifiedIsomorphismStatement`.

Source: Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
§13.5 and the integer-shift argument of Theorem 13.5.1, with
Propositions 8.5.16 and A.5.19. The corrections of 1 November 2024 have
no entry for Theorem 13.5.1.
