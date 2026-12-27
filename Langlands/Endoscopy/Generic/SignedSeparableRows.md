# Quotient orbital rows covering separable signed fibers

`SignedSeparableRowsStatement` uses the signed adjoint of a finite normed extension $E/F$ over a characteristic zero nonarchimedean local field. The matrix coordinates $i$ embed the space $T$ onto the skew space. The group coordinates embed $H$ onto the fixed group of the twist and identify the action with conjugation. The statement uses a Haar measure $\nu$ on $H$ invariant under right translation.

For every $v\in T$ with separable characteristic polynomial of $i(v)$, the statement gives a nonempty finite `Tempered.OrbitRow` with weight one on each term. Its orbits are closed and pairwise disjoint. They cover exactly the points with the same characteristic polynomial as $i(v)$, equivalently those whose matrices are conjugate to $i(v)$ in $\mathrm{GL}_n(E)$. By the fields of `Tempered.OrbitTerm`, the quotient measures are compatible with $\nu$ and Haar measures on the stabilizers, and all Schwartz–Bruhat tests are integrable on them.

This is a row construction for `SignedSeparableSlicesStatement`. It combines finiteness of the signed orbits, closedness from a separable annihilator and unimodularity of the stabilizers. The unit weights allow subsequent reweighting. The statement does not prescribe transfer factors or a particular choice of stabilizer measures.
