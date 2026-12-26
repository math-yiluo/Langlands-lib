# The fixed torus from a stable positive system

`PinnedFixedStatement` gives the full fixed subgroup as a torus for a simply connected semisimple group with a splitting action. The permutation of roots preserves the simple roots, the pullback by the twist permutes an integral basis of characters of the transported torus, and the kernel inclusion gives `FixedTorus.Model` over the splitting field.

## Setting

The geometric pinning of $G$ over $K/F$ gives a maximal split torus and a positive system. An isomorphism $e$ identifies the pinned torus with $T_K$. A `SplittingAction` records a permutation of roots preserving positivity and matching the action of $\theta$ by inverse pullback on the transported roots and by pushforward on coroots. These hypotheses hold by definition for the root action in a `SplittingFrame`. No rationality of $e$ over $F$ is required.

## Origin

The connectedness assertion at the start of the proof of Kottwitz and Shelstad, Proposition 2.2.3, follows here by using the simple coroot basis in the simply connected case. Its dual basis consists of the fundamental weights. Pullback permutes those weights by the inverse of the permutation of simple coroots. This is the integral criterion in `FixedKernelStatement` for the whole kernel of $\theta-1$ to be a torus. The statement takes the stable root action as input and does not assert existence of a stable Borel subgroup.

## Sources

- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §2.2, pp. 4–5, admissibility and Proposition 2.2.3.
