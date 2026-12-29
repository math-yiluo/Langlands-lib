# Aligning the ambient and endoscopic dual tori

`MatrixAlignmentStatement` formulates the choice of compatible tori in
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.5, p. 9, in the complex matrix model of an endoscopic datum.

Let $R$ and $S$ be closed matrix realizations of two pinned groups over
$\mathbb C$ with images $\hat G$ and $\hat G'$ equal to the ambient and
endoscopic dual groups of the datum. Suppose the twist matrix has finite
order and acts on $R$ by a pinned automorphism $b$. The statement keeps
$S$ fixed and replaces $R$ by $R'=R\circ\operatorname{Int}(x)$ for some
complex point $x$. The new realization is closed and has the same image.
Write $A,B$ for the restrictions of $R',S$ to their pinned tori and
$T_A,T_B$ for the matrix subgroups of their complex points. Then $A,B$
are closed embeddings with
$$
 T_B=T_A\cap\hat G',\qquad T_A=Z_{\hat G}(T_B).
$$
Moreover $\tilde s A(t)\tilde s^{-1}=A(b(t))$ for every torus point $t$.

The second equality expresses the regularity of the smaller torus in the
ambient group. The intersection and action identities supply the hypotheses
for `MatrixFixedTorusStatement`, which describes the integral cocharacters
of the fixed torus. The statement concerns the group embeddings and makes
no assertion that an extension by the Weil group splits.
