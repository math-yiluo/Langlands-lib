# Realizing a free module by a tower

This gives the essential surjectivity argument for the tower construction of Fontaine, *Groupes p-divisibles sur les corps locaux*, III §6, pp. 161–162. The operators descend to $M/p^nM$ since their scalar automorphisms fix $p$. Each quotient has finite length by `DieudonneSystem.length_reduction`. Finite essential surjectivity gives a group scheme and a quotient map from $M$ for each $n$.

For $m\le n$, use the finite correspondence to realize projection from degree $n$ to degree $m$ and multiplication by $p^{n-m}$ in the reverse direction. Both maps descend from $M$. Testing on representatives proves the composition and multiplication identities. For short exactness, the kernel of reduction from degree $m+n$ to $n$ consists of the multiples of $p^n$. Multiplication by $p^n$ on representatives is injective from degree $m$ into degree $m+n$ by cancellation in the free module. The finite exactness criterion then gives the affine fppf short exact sequence.

The chosen projections form an intertwiner from $M$ to the tower limit. At level one the two projections are onto with kernel $p$ times the source, so `DieudonneSystem.bijective_of_mod` gives bijectivity. The inverse intertwines both operators. Combining this isomorphism with the morphism and numerical results gives `FiniteDieudonneRealization.integral`.
