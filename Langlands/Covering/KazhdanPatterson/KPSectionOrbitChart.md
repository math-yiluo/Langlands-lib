# Separating central translates of a regular star orbit

Let $x$ be a matrix over a characteristic zero nonarchimedean local field and suppose $x^n$ is regular semisimple. Write $S$ for the corrected star map. Given any neighborhood of $S(x)$ in the locally split cover, `exists_kpSectionOrbitChart` gives a compact clopen subset $B$ of that neighborhood containing $S(x)$ and projecting to regular semisimple elements. Its separation property is

$$\iota(a) S(g^{-1}xg)\in B \quad\Longrightarrow\quad a=1.$$

Here $\iota$ embeds the coefficient group of $n$th roots of unity. This ensures that the coefficient sum for a test supported inside the chart can have only the identity term on the specified orbit.

The proof uses `kpSectionOrbitNeighborhood`. For regular semisimple $x,t$ with the same centralizer, viewing each orbit as a copy of the common quotient shows that requiring $g^{-1}tg$ to lie in a sufficiently small open neighborhood of $t$ forces $g^{-1}xg$ to lie in any prescribed neighborhood of $x$. In Lean, the open subset of the quotient coming from the first orbit is written as a preimage under the embedding of the second orbit.

Take $t=x^n$, which has the same centralizer as $x$. Start with an open set $U$ about $S(x)$ on which projection is injective. By continuity of the star at $x$ the preceding result gives an open neighborhood $W$ of $x^n$ such that $g^{-1}x^ng\in W$ forces $S(g^{-1}xg)\in U$. Choose $B$ inside $U$ with regular projection in $W$ and inside the original neighborhood. A translated star in $B$ and its untranslated star are then both in $U$ with the same projection, so they agree.
