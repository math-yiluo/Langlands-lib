# Descent of a locally periodic algebra

Let $k$ have finite order $q$ and let $\Omega$ be its algebraic closure. Let $B$ be a commutative $\Omega$-algebra with a ring endomorphism $T$ satisfying `PeriodicFrobenius` over $k$. Its fixed elements form a $k$-subalgebra $C$. The canonical map
\[
\Omega\otimes_k C \longrightarrow B,\qquad a\otimes x\longmapsto ax
\]
is an isomorphism intertwining scalar Frobenius with $T$. In particular $C$ has finite type over $k$ when $B$ has finite type over $\Omega$, and its scalar extension to $\Omega$ is a domain when $B$ is.

Surjectivity follows because fixed vectors span. The kernel is a Frobenius-stable ideal, so if it were nonzero it would contain $1\otimes x$ for a nonzero fixed element $x$, impossible by the formula for the map. Finite type descends by faithful flatness.

A $k$-algebra point $x:C\to\Omega$ with values fixed by the $n$-th power of Frobenius gives an $\Omega$-algebra point $y:B\to\Omega$ with $y(T^nb)=y(b)^{q^n}$. Extend $x$ by scalars and use the inverse of the isomorphism. The equality on pure tensors extends to sums by additivity of the field automorphism.

These lemmas implement descent for the twisted point argument in the arithmetic of Frobenius traces over finite extensions, motivated by Ngô §8.8.3.
