# Cartan coordinates for the split quotient

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §5.7, p. 102,
uses the Weyl action on the split Cartan to express the conductor and
the valuations of the roots. These statements specify the coordinates
in which to apply the calculation of Goresky–Kottwitz–MacPherson,
*Codimensions of root valuation strata*, Lemma 8.2.1, p. 18.

Write $X$ for the character lattice. The Lie algebra is the dual of
$k\otimes_{\mathbb Z}X$. The form `rootForm k P i` evaluates a functional
on $1\otimes\alpha_i$, and `cartanBasis k B` is dual to the extension
of an integral basis $B$ of $X$.

`CartanActionStatement` identifies the rank defect of the action of $w$
with `Local.generatorConductor`. The matrix of this action is obtained by
reducing an integral matrix $M$ with $M^{\operatorname{ord}(w)}=1$.
Evaluation of $\alpha_i$ on $wv$ is evaluation of $w^{-1}\alpha_i$ on $v$.
The inverse occurs because the action on functionals is contragredient.

`CartanCoordinatesStatement` takes a reduced root datum with finite root
set and finite free character and cocharacter lattices, a base in good
characteristic, and homogeneous basic invariants. In the above coordinates
the generator polynomials are fixed by every Weyl substitution. The
pullback of the discriminant is the product of the linear polynomials for
all roots. The square of the determinant of the matrix of gradients in
rows is that same product times a nonzero scalar.
