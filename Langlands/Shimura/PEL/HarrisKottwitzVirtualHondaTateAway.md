# Local splitting away from the residue characteristic

For a virtual twist $X$ of period $r$, let a number field $M$ act by rational endomorphisms via $\rho$ and suppose $\rho(g)$ is virtual Frobenius for some $g\in M$. Write $C$ for the centralizer of $\rho(M)$ in the geometric rational endomorphisms.

`VirtualAwaySplittingStatement` gives $C$ an $M$-algebra structure with structural map $\rho$ and compatible rational scalars. For every prime $\ell\ne p$ and every common extension field $W$ of $M$ and $\mathbb Q_\ell$, the algebra $W\otimes_M C$ is isomorphic to a square matrix algebra over $W$. In particular this applies to completions above $\ell$ with their local field structures.

This is the away-from-$p$ calculation for the virtual endomorphism algebra, derived from the prime-to-$p$ Tate comparison in Kottwitz, *Points on some Shimura varieties over finite fields* (1992), pp. 406–407. It does not impose that $g$ generate $M$.
