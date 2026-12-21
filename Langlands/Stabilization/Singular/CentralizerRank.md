# Maximal rank of a connected reductive point centralizer

Let $G$ and $I$ be connected reductive groups over a field $k$, let $x\in G(k)$ and suppose $i:I\to G$ represents the centralizer of $x$ on all test schemes. Let $E$ be a separable closure of $k$.

`CentralizerRankStatement` asserts that $i$ is a closed subgroup inclusion and that for every maximal torus $j:T\to I$, some $t\in T(k)$ has $i(j(t))=x$ and the composite $T\to G$ is a maximal torus. Moreover the induced homomorphism
$$
\pi_1(I)\longrightarrow \pi_1(G)
$$
on algebraic fundamental groups computed over $E$ is surjective.

This is a structural step in the dual-centre comparison for Kottwitz, *Stable trace formula: elliptic singular terms* (1986), p. 395. Sharing a maximal torus gives a common cocharacter lattice presenting both fundamental groups. The surjectivity is the character-group condition used for the inclusion of dual centres in `RelativeRatioStatement`. The connected reductivity of the full point centralizer is a hypothesis here.
