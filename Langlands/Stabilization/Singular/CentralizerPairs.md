# Geometric root and coroot pairs in the full centralizer

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §3.1, p. 378, identifies the roots of the connected semisimple centralizer and compares the corresponding coroots. `CentralizerPairsStatement` records the formula on both integral lattices when the full centralizer is connected reductive.

Let $F$ have characteristic zero. Let $i:T\to G$ be a maximal torus over $F$ of a connected reductive group, and $t\in T(F)$. Suppose $I$ is connected reductive and $c:I\to G$ is a closed subgroup representing the full point centralizer of $i(t)$. Suppose $a:T\to I$ is an $F$-homomorphism with $c\circ a=i$.

Then $a$ is a maximal torus of $I$. For every geometric character and cocharacter pair $p=(\alpha,\nu)$ of $T$,
$$
 p\in R(I,a) \quad\Longleftrightarrow\quad p\in R(G,i)\ \text{and}\ \alpha(t)=1.
$$
Here $R$ is `GeometricRoot.pairs`, the set of root and coroot pairs from geometric root data. `IsTrivialAtPoint` evaluates the character over the algebraic closure at the base change of $t$. Thus each retained root keeps its ambient coroot. This formulation includes singular $i(t)$ and makes no ellipticity assumption.
