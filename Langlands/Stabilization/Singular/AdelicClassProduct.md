# Restricted product of local conjugacy classes

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), Proposition 8.2 on pp. 390–391 and equation (9.3.1) on p. 393, uses adelic conjugacy classes coming from a specified geometric class. `AdelicClassProductStatement` gives a derived description of this index set for the expansion of products of local sums.

Over a number field $F$ take an affine group scheme $G$ locally of finite type and a `SemisimpleDatum`. This includes connected reductive $J$ and $G$ with an inner identification, represented derived groups with the one for $G$ simply connected, and a section of $J$ with represented connected reductive full centralizer and represented inverse image in the derived group. Write $z$ for the transported geometric point over $\overline F$. Fix an adelic conjugacy class $a$ matching $z$ over $\mathbb A_F\otimes_F\overline F$.

At each place $v$, `MatchesAt` asks that a local conjugacy class have the class of $z$ after mapping the two sides into $G(F_v\otimes_F\overline F)$ by the two tensor inclusions. Equivalently one may compare them in $G(A)$ for any commutative $F$-algebra $A$ equipped with an injective $F$-algebra map from $F_v$ and an $F$-algebra map from $\overline F$. In particular one can use a local algebraic closure with the chosen embeddings.

A family of ordinary local conjugacy classes occurs as the family of components of a unique adelic class over $z$ if and only if it matches at every place and differs from the components of $a$ at only finitely many places. Existence of $a$ is a hypothesis throughout. This concerns adelic realization only and imposes no rationality condition on the resulting class.
