# Polynomial and trace discriminants

`Langlands.CommutativeAlgebra.MonogenicDiscriminantStatement` compares
the two discriminants needed for the monogenic order calculation of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §3.6, pp. 45–46. The
comparison is stated for an arbitrary domain $R$ with fraction field $K$.

Suppose $P\in R[X]$ is monic, of positive degree $n$, and separable after
mapping to $K[X]$. Let $x$ be the distinguished root in $R[X]/(P)$. Then

$$\det\big(\operatorname{Tr}_{R[X]/(P)\,/\,R}(x^{i+j})\big)_{0\leq i,j<n}
=\operatorname{discr}(P).$$

The right side uses `Polynomial.discr`, with the usual resultant sign.
The formulation allows a reducible generic polynomial and repeated roots
in residue fields. This comparison permits a calculation with trace pairings
on lattices to give the order of the polynomial discriminant.
