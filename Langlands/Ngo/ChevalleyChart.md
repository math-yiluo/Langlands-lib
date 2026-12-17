# Extending functions from toral conjugates

This module supplies two specialization arguments for Chevalley restriction. Write $C$ for the Lie function algebra, $S$ for the toral function algebra, and $H$ for the group coordinate algebra. `Extends p F s` says that $F(\operatorname{Ad}(g)\xi)=s(\xi)$ for every group element and toral vector over every test algebra, with the inclusion of the toral Lie algebra understood.

## From a field to all test algebras

By `extends_of_generic`, to find such an $F$ for a given $s$ it suffices to find a lift at each field point where evaluation on $C$ is injective. The algebra $D=H\otimes_k S$ carries the universal pair of a group point and a toral vector, by the affine group coordinates and the toral tangent equivalence. It is a domain since $H$ is a domain by smoothness and connectedness and $S$ is polynomial. Evaluation on the conjugate of the universal pair embeds $C$ into $D$ since it specializes to the point supplied by `dominance`. The field hypothesis therefore supplies a lift at the induced point in the fraction field of $D$. The equality holds in $D$ by injectivity, and every pair is obtained by specialization.

## Invariance

`invariant` shows that such an $F$ is adjoint-invariant. Invariance on conjugates of toral vectors follows by multiplying group points. For a test algebra $A$ and a group element over $A$, it suffices to check invariance on the universal Lie vector extended to $A\otimes_k C$. Indeed, substitution of any $A$-valued Lie vector maps this identity to the desired one. Choose an injective evaluation $C\to L$ on a conjugate of a toral element by `dominance`. Since $A$ is flat over the field, $A\otimes_k C\to A\otimes_k L$ is injective. Here the universal Lie vector becomes a conjugate of a toral vector, so invariance holds. This argument applies also to test algebras with nilpotents.
