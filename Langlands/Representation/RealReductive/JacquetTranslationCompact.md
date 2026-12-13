# The extremal finite-dimensional shift at a regular compact parameter

This module proves the weight separation used in the translation of Jacquet weights in Wallach, *Real Reductive Groups I*, §6.8.1. The proof derives the separation from the Weyl orbit description of infinitesimal characters and the chamber geometry of the compact Cartan.

Let $X_0$ define the positive roots of the regular analytically integral parameter $\lambda$. Write $D=-iX_0$ in the complex Cartan, and let $\Lambda$ and $M$ denote the complex-linear extensions of $\lambda$ and of the given highest weight $\mu$. The real grade of a weight $\eta$ is $\operatorname{Re}\eta(D)$.

## Regularity and signs

`compact_regular` obtains real regularity of $D$ from the ordered adjoint weight basis. To compare the signs on roots and coroots, choose a nonzero coordinate of a root vector in that basis. This identifies the reflection root with the extension of a compact Cartan root $\alpha$. Scaling a bracket of opposite root vectors produces its normalized coroot, which is unique by `ReflectionRoot.root_injective`.

Compact Cartan roots and the differential of a character on the compact Cartan are imaginary on the real Cartan. Thus $\alpha(D)=\operatorname{Im}\alpha(X_0)$ is real, while the coroot evaluation of $\Lambda$ is $2\langle\lambda,\alpha\rangle/\langle\alpha,\alpha\rangle$. The two evaluations have the same strict sign by regularity and the equality of positive systems. `compact_dominance` gives the positive case.

## The maximum on the Weyl orbit

Choose $s$ maximizing $\operatorname{Re}(s\Lambda)(D)$ in the finite Weyl group. Comparing $s$ with the product of a root reflection and $s$ gives
$$
\operatorname{Re}(s\Lambda)(\alpha^\vee)\,\alpha(D)\geq 0.
$$
The first factor is nonzero because the Weyl group permutes coroots. Hence $s\Lambda$ and $\Lambda$ are in the same open chamber for the real coroot evaluations. The reflection arrangement theorem `eq_one_of_sameChamber` gives $s=1$. In particular `dominant_max` shows that any element attaining at least the grade of $\Lambda$ is the identity.

## The finite factor

For a finite-dimensional $(\mathfrak g,K)$-module, a Lie-stable subspace is stable under every compact one-parameter subgroup arising from the compact Lie algebra. Indeed, a linear functional annihilating the subspace gives coefficients satisfying a homogeneous linear differential system with zero initial data. Connectedness of $G$ gives connectedness of $K$, so `closure_range_expG` extends stability to all of $K$. Irreducibility then makes a nonzero highest weight vector cyclic.

Apply `compactCartanWeightSpaces_of_cyclic_lowestWeight` for the chamber defined by $-X_0$. The Cartan weight spaces span the finite factor, and every weight is $\mu$ plus a sum of roots negative on the original chamber. Consequently $M$ has maximal grade. Extend the chosen vector to a weight basis and reindex it by the finite dimension.

If a basis weight $\eta$ and $M$ give the same shifted character, `highestWeightParameterCharacter_eq_iff` supplies $s$ with $s(\Lambda+\eta)=\Lambda+M$. The Weyl group permutes the weights, so the grade of $s\eta$ is at most that of $M$. Hence $s\Lambda$ has grade at least that of $\Lambda$. The maximum argument forces $s=1$, and `isolated_shift` gives $\eta=M$. The theorem `compact_weights` combines this conclusion with the eigenbasis and maximal grade.
