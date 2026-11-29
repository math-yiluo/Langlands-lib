# Compactness of the quotient by the kernel flag subgroup

Let \(A\) be a finite-dimensional semisimple algebra with its module
topology over a nonarchimedean local field. For a nilpotent \(x\), the
closed subgroup \(P\) of units preserving all left kernels of right
multiplication by \(x^k\) has compact left quotient \(P\backslash A^\times\).
`kernelFlagQuotientCompact` proves this for the quotient of the actual
unit group.

The compact order with idempotent generators of all left ideals provides
an integral splitting of the kernel flag of every conjugate of \(x\).
Two orthogonal splittings \((e_i)\), \((f_i)\) of the same flag satisfy
\(e_i f_i e_i=e_i\) and \(f_i e_i f_i=f_i\). These identities follow by
subtracting the projectors onto two consecutive left kernels. They make
\(\sum_i f_i e_i\) and \(\sum_i e_i f_i\) inverse units, and the first unit
conjugates each \(e_i\) to \(f_i\).

The tuples of complete orthogonal idempotents in the order form a
closed subset of a finite product of compact sets. Near such a tuple
\((f_i)\), the same formula \(\sum_i b_i f_i\) for a nearby tuple
\((b_i)\) takes values in a fixed compact neighbourhood of the identity
in the unit group. It intertwines the two tuples. A finite subcover
therefore gives a compact set of units representing all integral
splittings conjugate to a fixed splitting. For each \(g\) in the unit
group, choose such a representative \(c\) of an integral splitting of
the flag of \(g^{-1}xg\). The translated flags coincide, so
\(gc^{-1}\in P\). The compact set thus maps onto the left quotient.

This compact quotient is the base of the kernel flag approach to
nilpotent orbital convergence. Kottwitz, *Harmonic analysis on reductive
p-adic groups and Lie algebras* (2005), §3.3, pp. 407–408, discusses
the convergence problem and a resolution constructed using
\(\mathfrak{sl}_2\)-triples. The kernel flag argument here uses a compact
idempotent order in the associative algebra and includes products of
matrix algebras over division algebras.
