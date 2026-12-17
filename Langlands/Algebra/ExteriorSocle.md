# The top exterior operator and the socle

Let $V$ be a vector space over a field $F$, with basis $b$ indexed by a
finite linearly ordered set $I$. Write $B_s$ for the ordered exterior
monomial on a subset $s$ and $A=\bigwedge_F V$. Let $M$ be a left
$A$-module of finite dimension over $F$ with its compatible scalar action.

`ExteriorSocleStatement` says that $M$ is free over $A$ if
$$
\bigcap_{\varnothing\ne s\subseteq I}\ker(B_s\colon M\to M)
\ \subseteq\ B_I M.
$$
The intersection is the socle, the subspace annihilated by the augmentation
ideal. The condition uses the image of one specific operator, the product
of all basis generators. No grading of $M$ is required.

This is an algebraic criterion for use in the projective fibre freeness
problem of Bao Châu Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Proposition 7.5.1, printed pp. 122–123. It is a separate deduction in
exterior algebra. In a cohomology application, one would need to put
each invariant class in the image of the top operator for the actual
homology action. The criterion itself has no cohomological hypotheses.
