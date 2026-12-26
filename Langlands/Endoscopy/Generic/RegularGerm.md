# Completing a family of regular orbits

`regularGerm` connects an orbit classification inside an invariant fiber to `germOrbits`. A group $G$ acts on an $F$-vector space $Y$, and a $G$-invariant map $\chi : Y \to F^b$ has fiber $N = \chi^{-1}(\chi(0))$ through zero, which meets only finitely many $G$-orbits. A predicate $P$ selects the regular points. The hypotheses are:

- the given finitely many points $x_a$ lie in $N$ and satisfy $P$, and a point $y$ lies in $N$ and satisfies $P$ exactly when there is a unique index $a$ with $y \in G x_a$;
- for each point $y$ of $N$ satisfying $P$, the complement $N \setminus G y$ is closed;
- a function `dim` equals $d$ at the points of $N$ satisfying $P$ and is smaller than $d$ at the other points of $N$;
- each point $y$ of $N$ satisfies `OrbitModulus` with exponent `dim y` and has a quotient orbital distribution;
- $R_0$ is a quotient orbital distribution at $x_{a_0}$.

For every index type $I$ the theorem gives a `CharacterGerm` $D$ with regular dimension $d$ and $D$`.regular` $a_0 = R_0$, together with lower representatives $z_j$ indexed by $D$`.K`. The fiber $\chi^{-1}(\chi(0))$ is the union of the orbits of the $x_a$ and of the $z_j$, and the complement in it of each orbit $G x_a$ is closed. Distinct regular indices give distinct orbits, no $x_a$ lies in an orbit of a $z_j$, and distinct lower indices give distinct orbits. Each $x_a$ and each $z_j$ has the corresponding quotient orbital distribution of $D$ and satisfies `OrbitModulus` with exponent $D$`.dim`, respectively $D$`.lowerDim` $j$.

## Proof

Invariance of $\chi$ implies that $N$ contains the orbit of each of its points. A point of $N$ missing all orbits $G x_a$ cannot satisfy $P$, since it would then lie in one of them, so its dimension is smaller than $d$. These are the hypotheses of `germOrbits`, which chooses the lower terms and keeps $R_0$ at $a_0$. Rewrite its covering of $N$ and the closed complements using the fiber equation $\chi^{-1}(\chi(0)) = N$. If $x_a \in G x_b$, then $a$ and $b$ are both indices whose orbit contains $x_a$, so they agree by the uniqueness hypothesis applied at $x_a$. This gives the distinctness of the regular orbits; `germOrbits` supplies the separation from the lower orbits and the distinctness of the lower orbits.
