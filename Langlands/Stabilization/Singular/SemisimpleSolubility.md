# Detecting empty semisimple classes

Fix a number field $F$, an affine group scheme $G$ locally of finite type over $F$ and `SemisimpleDatum` for $G$ with geometric point $x$. The set of ordinary adelic conjugacy classes mapping to the geometric class of $x$ is nonempty if and only if there is a matching local conjugacy class at every place. Here `MatchesAt` tests conjugacy over $F_v\otimes_F\overline F$.

Equivalently, at each place one may exhibit a point $y_v\in G(F_v)$ and a commutative $F$-algebra $A_v$ with an injection $F_v\hookrightarrow A_v$ and an $F$-algebra map $\overline F\to A_v$ such that the two images of $x$ and $y_v$ are conjugate. Both the points and the test algebras are existentially quantified. There is no claim that arbitrarily chosen local representatives form an adelic point.

This is a criterion for the index set in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §9.3, p. 393, (9.3.1). It separates the geometric reason for an empty sum from the local orbital integral matching that gives vanishing on the other side.
