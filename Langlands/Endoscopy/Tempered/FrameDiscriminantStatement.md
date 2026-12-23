# A quotient determinant from two Gram determinants

`Langlands.Endoscopy.Tempered.FrameDiscriminantStatement` is a linear
algebra calculation for the comparison of regular orbital terms in
[AGIKMS v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4, pp. 188–189.
It compares the determinant on the quotient by the infinitesimal
centralizer with pairings on a centralizer basis and a fixed complement.

Let $Y$ be a finite dimensional space over a field $F$. For a linear map
$d:Y\to Y$ let `frameDiscriminant` be $D(d)=\det(\bar d)$ for the induced
operator $\bar d$ on $Y/\ker d$. This is the quotient construction used
in `Weighted.lieDiscriminant` for an adjoint map. Given a bilinear form
$\beta$ and two families indexed by the same finite set, write
$$
 P_\beta(a,b)=\det(\beta(a_i,b_j))_{i,j}
$$
for `framePairing`.

Suppose $\beta$ is nondegenerate and $\beta(y,dz)=-\beta(dy,z)$. Let
$c$ span $\ker d$ and let $M=(c,p)$ be a basis of $Y$ with the two
families indexed by the summands of a disjoint union. Then
$$
 P_\beta(M,M)\,D(d)=P_\beta(c,c)\,P_\beta(p,dp).
$$
Both $P_\beta(M,M)$ and $P_\beta(p,dp)$ are nonzero. No invertibility of
$\bar d$ is assumed, so the equality also makes sense at a nilpotent
adjoint operator.
