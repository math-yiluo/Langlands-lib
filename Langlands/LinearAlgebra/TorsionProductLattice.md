# Bases of a lattice stable under a torsion generator

Let $R$ be an integrally closed domain with fraction field $K$. For finitely
many finite separable extensions $L_i/K$, suppose the integral closures $O_i$
of $R$ in $L_i$ are principal ideal domains with fraction fields $L_i$.
Take vector spaces $V_i$ over $L_i$ with compatible scalar restrictions and a
full, finitely generated $R$-lattice $M$ in $\prod_i V_i$.

Suppose $x$ generates $\prod_i L_i$ as a $K$-algebra, $x^m=1$ with $m$ a
unit in $R$, and componentwise multiplication by $x$ preserves $M$.
`TorsionProductLattice` asserts that each $V_i$ has a basis indexed by
$\operatorname{Fin}(\dim_{L_i} V_i)$ such that $v\in M$ exactly when the
coordinates of every $v_i$ in that basis lie in the image of $O_i$.
This gives the lattice step in the centralizer restriction of Kazhdan–Patterson,
*Towards a generalized Shimura correspondence* (1986), Theorem 5.2, p. 212.

## Proof

`torsion_product_smul_mem` uses `torsionProductIntegralOrder` to write any
integral tuple as a polynomial over $R$ in $x$. Polynomial induction gives
stability under that tuple. In particular multiplication by a scalar in $O_i$
followed by inclusion in the $i$th coordinate, with zeros elsewhere, takes the
projection of $M$ back to $M$.

Each projection is therefore an $O_i$-module. It is finitely generated already
over $R$, and spans $V_i$ over $K$ by surjectivity of the coordinate map.
Hence it is an $O_i$-lattice and is free over the PID $O_i$.
`exists_basis_lattice_iff` extends a basis of a lattice to its fraction field
and compares the expansions in the two bases. Applying this to each projection
gives the coordinate test. For its converse, `torsionProductLattice` sums the
individual coordinates inside $M$.
