# A global parabolic and Levi from a marked torus at one full place

Arthur, *A stable trace formula III*, §7, pp. 97–101, requires a global pair
whose local comparisons in (7.4) include the given Levi and elliptic maximal
torus. `TorusLeviGlobalizationStatement` isolates the construction of the pair
once the global ambient group and maximal torus are given.

Let $E/F$ be a Galois extension of number fields, $v$ a finite place with
a unique extension to $E$, and $L=F_v$. Let $i:T\to G$ be a maximal torus in
a connected reductive group over $F$, split as a torus by $E$. Over $L$
let $j:T_L\to H$ be a maximal torus in a connected reductive group, with a
factorization through a rational Levi $N$ of a parabolic $Q\subset H$.

There are an $F$-cocharacter $\nu$ of $T$, a parabolic $P$ of $G$, a rational
Levi $M$ in $P$, and a maximal torus embedding $t:T\to M$ inducing $i$.
The parabolic and Levi of $i\nu$ are $P,M$, and those of $j\nu_L$ are the
prescribed $Q,N$. For every field extension $K/L$ and every isomorphism
$(G_L)_K\simeq H_K$ carrying the marked embedding to $j_K$,

* there is a unique pair of isomorphisms on the parabolics and on the Levi
  subgroups over $K$ making the entire chains from the torus commute,
* $M$ is proper in $G$ exactly when $N$ is proper in $H$, and
* all $F$-cocharacters of $T$ are central in $M$ exactly when all
  $L$-cocharacters of $T_L$ are central in $N$.

This last test expresses ellipticity. The construction uses a presentation
of the local pair by a cocharacter of the specified torus, descent of that
cocharacter at the full place, and rational parabolic realization over $F$.
The comparison follows by transport of the presentations. It is conditional
on the ambient isomorphism and does not construct the global group or torus.
