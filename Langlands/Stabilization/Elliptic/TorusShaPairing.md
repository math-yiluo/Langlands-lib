# Characters of first homology modulo corestrictions

The module `Langlands.Stabilization.Elliptic.TorusShaPairing` provides the Pontryagin duality
used for the duality of the localization kernels of tori.

`unitsToChar`, `charToUnits` and `unitsCharEquiv` identify homomorphisms $Q \to \mathbb C^\times$
(written additively) with the complex additive characters `AddChar Q ℂ`; `precompose` transports
additive characters along an additive equivalence.

For a group $G$, a representation $A$ and a family of subgroups $H_i$, the Library's
`CharacterDuality.sha` is the group of classes of crossed homomorphisms
$G \to \operatorname{Hom}(A, \mathbb C^\times)$ whose restrictions to all $H_i$ vanish, and
`CharacterDuality.shaChar_bijective` identifies it with the homomorphisms from $H_1(G, A)$ to
$\mathbb C^\times$ trivial on the corestrictions. `shaCharEquiv` composes this with
`unitsCharEquiv`, so `sha` is the character group of $H_1(G, A)$ modulo
$\sum_i \operatorname{Cor} H_1(H_i, A)$ (`CharacterDuality.coresRange`). When this quotient is
finite, `homologyPairing` uses Mathlib's double duality `AddChar.doubleDualEquiv` to identify the
quotient with the character group of `sha`; `homologyPairing_apply` evaluates it.

`finite_H1` shows that first group homology of a finite group with coefficients in a finitely
generated representation over the integers is finite: the cycles form a finitely generated abelian
group, and homology is killed by the order of the group (the Library's
`PGroupVanishing.card_smul_eq_zero`), so it is a finitely generated torsion group.
