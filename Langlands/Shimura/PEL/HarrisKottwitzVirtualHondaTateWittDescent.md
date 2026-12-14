# Descent along a periodic Witt lattice

Let $W$ be the Witt ring of an algebraically closed field of characteristic $p$, and let $K$ be its fraction field. `VirtualWittDescentStatement` concerns an injective Frobenius-semilinear endomorphism $D$ of a finite dimensional $K$-space $V$. Assume a positive power maps a finitely generated spanning $W$-submodule onto itself. Then the fixed space over $\mathbb Q_p$ has dimension $\dim_K V$, and any faithful $K$-linear action of a $\mathbb Q_p$-algebra commuting with $D$ restricts to a faithful action on that space.

This criterion for descent of a commutant action follows from the periodic submodule spanning result and the description of the fixed field of Witt Frobenius. The scalar embedding used throughout is `DieudonneModule.padicToWittFraction`.
