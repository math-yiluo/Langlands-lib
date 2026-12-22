# The product of descent coefficients along a flag

`DescentFlagLaws` is the Euclidean and center-index identity used to
regroup the expansion in Mœglin–Waldspurger, vol. 1, II.2.11–13
(pp. 274–276). It restates the calculation of II.1.7(5) (pp. 200–201)
using the indices from II.2.11. All six capital letters denote **split
component spaces**, so the inclusions reverse those of the Levi spaces.
Write $L,K,P$ for the spaces of $L_1,L_2,L'$ respectively. Thus
$G\subseteq L\subseteq K\subseteq R$ and $G\subseteq P\subseteq M\cap K$
with $M\subseteq R$.

For $d$ as in `descentD` the identity is
$$
 d^P_R(M,K)\,d^G_K(P,L) = \mathbf 1_{P=M\cap K}\,d^G_R(M,L).
$$
This includes the zero coefficients. If the rightmost coefficient is nonzero,
there is exactly one split component contributing, namely $M\cap K$. The
realization of that intersection by a Levi is a separate geometric question.

For the stable variant in II.2.13, use `descentE` with fixed dual centers
in a common commutative group. The hypotheses include $Z_G\subseteq Z_P
\subseteq Z_M$ and require $Z_K=Z_P Z_L$ when $d^G_K(P,L)\ne 0$. This last
hypothesis permits the index of $Z_G$ in $Z_M\cap Z_L$ to split into the two
indices in the intermediate coefficients. Under these assumptions the same
identity holds with $e$ throughout. No assertion about the realization of
these subgroups by particular dual groups is required for the identity.
