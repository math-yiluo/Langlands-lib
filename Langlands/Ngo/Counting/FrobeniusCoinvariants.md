# Local components and Galois coinvariants

`FrobeniusCoinvariantsStatement` isolates a calculation suggested by the descriptions of torus duality and local components in Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), §1.6 (printed pp. 15–16) and Lemmas 3.9.3–4 (printed p. 51). It compares the groups whose torsion enters the order criterion for Lemma 8.2.4 (printed p. 143).

Let $M$ be an integral representation of $\Gamma$ with locally constant orbit maps. Take a subgroup $I$ and an element $F$ satisfying `IsFrobeniusLift`. Suppose $C=M_I$ is finitely generated and has an automorphism $s_C$ taking the class of $m$ to that of $Fm$. Let $q:P\to C$ be an equivariant surjection from a commutative group with automorphism $s$. Assume $d\mapsto d/s(d)$ is surjective on $\ker q$.

There is a unique isomorphism $P_s\simeq M_\Gamma$ taking $[p]$ to $[m]$ whenever $q(p)=[m]$ and admitting the stated restriction to torsion. On the left the torsion uses the multiplicative group convention, and on the right it is the torsion submodule over $\mathbb Z$. Both are compared in multiplicative notation.

In the local application, $P$ is the geometric Picard group for the neutral integral model, $M$ is the cocharacter lattice and $F$ lifts geometric Frobenius. The component identification and Lang surjectivity are hypotheses. The statement gives no identification of a duality pairing with a specific Frobenius evaluation map.
