# Reduction to a connected adjoint spin cover

Suppose a linear real reductive group $H$ in a real algebra $B$ has a
continuous surjective homomorphism $p$ onto $G$ with finite central kernel.
Assume the preimage of the prescribed maximal compact subgroup is the
prescribed maximal compact subgroup of $H$. Suppose also that $j$ is a
continuous homomorphism from $H$ to the multiplicative monoid of the Clifford
algebra of the regular trace quadratic form on the Lie algebra of $G$.
Require its values to be fixed by the grade involution, to have reversion
norm one, and to intertwine the Clifford generators with the adjoint action
through $p$.

Then `AdjointSpinCoverStatement` holds. In particular, when $G$ is connected,
there exists a connected lift with a finite central covering projection and
the same requirements on the maximal compact subgroup and Clifford map.
Here $G$ has universe $v$ and the ambient algebras have universe $u$. The
input $H$ may have universe $\max(u,v)$, while the conclusion asks for the
covering group in universe $v$.

This internal reduction isolates the topology and size issues in the
Clifford construction motivated by Knapp (1986), Theorem 9.20, printed
pp. 310–311. The Clifford hypotheses and the universe change are specific
to this formulation.
