# Multiplication coordinates for regular elliptic restriction

This algebraic reduction supplies the field coordinates used in the
regular elliptic calculation of Waldspurger (1991), VIII.1. Suppose
$E/F$ is cyclic of degree $r$ and the restriction to $F$ of a matrix
$\gamma\in\mathrm{GL}_{m+1}(E)$ is regular elliptic. Then there is a
field $K/E$ of degree $m+1$ and a generator $z\in K^\times$ of $K/F$
such that in every $E$-basis of $K$, multiplication by $z$ is conjugate
to $\gamma$ over $E$. In particular the basis can be specified after the
field and generator have been chosen.

`cyclicInductionEllipticMultiplication` first uses
`isRegularElliptic_restrictionEmbedding_iff` to deduce that the characteristic
polynomial of $\gamma$ is separable and irreducible. Adjoining a root
gives $K$. Evaluation at $\gamma$ proves the root is nonzero. Its
multiplication matrix has the same characteristic polynomial by the power
basis formula and hence is conjugate to $\gamma$ by separability.

In the tower basis the restricted matrix represents multiplication by the
same root over $F$. Its characteristic polynomial is irreducible by the
original ellipticity hypothesis. The lemma
`adjoin_eq_top_of_irreducible_multiplicationMatrix` applies Cayley–Hamilton
and injectivity of the multiplication representation to show that the
minimal polynomial divides this characteristic polynomial. Both are monic
and irreducible. Equality of degrees then gives $F(z)=K$.
