# The positive subgroup of a local torus

Let $T$ be a torus over a nonarchimedean local field $F$ with residue
characteristic $p$. With the canonical local field topology on $T(F)$, put
$$
P=\{x\in T(F)\mid x^{p^n}\longrightarrow 1\text{ as }n\longrightarrow\infty\}.
$$
This is `torusPositive T hT`. Commutativity and continuity of multiplication
and inversion give the subgroup laws. The proof `hT` that the underlying
group scheme is a torus supplies smoothness for the point topology.

Let $K$ be `Plancherel.rationalCommonNormKernel`, the common kernel of
the absolute values of all $F$-rational characters. `TorusPositiveStatement`
states that $P$ is open and pro-$p$, lies in $K$ and contains every pro-$p$
subgroup of $T(F)$. Moreover an open pro-$p$ subgroup $V\subseteq K$ with
$[K:V]$ prime to $p$ equals $P$. Here `V.relIndex K` is the index in $K$.
The topological pro-$p$ condition includes compactness and total
disconnectedness, with each quotient by an open normal subgroup a $p$-group.

The criterion is derived for use with Waldspurger, *Endoscopie et changement
de caractéristique*, §§2.2–2.3 and Lemma 3.1.1(1). The latter prescribes the
mass of the kernel of reduction. For a torus one can use the criterion once
the kernel is known to be open pro-$p$ in $T(F)$ and of prime-to-$p$ index
in $K$. This formulation avoids choosing coordinates on a splitting torus.
It does not construct a reduction map or identify any particular integral
model's special fibre. The statement itself has no tameness hypothesis.
