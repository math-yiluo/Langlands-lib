# Positive induction for a rational cocharacter

`Support.DynamicFlag.positive` constructs the positive presentation used to isolate a sorted summand in the argument for AGIKMS, Theorem 6.5.1, p. 114. This is an auxiliary geometric construction. It applies to the full inducing module, which can be reducible.

Fix a cocharacter of a connected reductive group over a nonarchimedean local field. Use its parabolic, centralizer and contracting subgroup on rational points, and use the contracting subgroup for the inverse cocharacter on the opposite side. For an unramified character of the represented Levi there are two hypotheses.

* `base` is normalized exponent tempered. This module is the pullback of the given inducing module to the represented Levi, twisted by the inverse character.
* `InChamber` places the real part of the character in the open restricted coroot chamber of the chosen positive presentation.

The construction `pair` applies `DynamicCommonLeviPresentations.commonData` to the two signs, which have the same centralizer. The two inclusions of the represented Levi therefore agree after composition into the ambient group. The dynamic intersection theorem on subgroup functors gives the intersection on points by evaluation at the base. Each root presentation supplies the multiplication isomorphism for its geometric radical. The positive presentation also supplies a maximal split torus to which relative root reflection existence applies. Finally `retwist` uses the identity on vectors. The two scalar factors cancel and the two changes of Levi coordinate compose to the identity.

This gives `PositiveFlag` for the exact point subgroups of `pointFlag`. The choice of character and the verification of the two representation-theoretic hypotheses for a particular packet remain separate.
