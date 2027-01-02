# Rational powers on a paired principal cut

`PrincipalCuts.PairedPowersStatement` supplies the matrix powers and
pinned chambers of [the rational ray comparison](LocalPrincipalMatrixRays.md)
for a reflection-stable cut in the odd orthogonal, symplectic or even
orthogonal case. It is a derived step in the comparison of the principal
Levi terms of Xu (2017), Appendix A, pp. 946–950, (A.2) and Proposition A.1,
(A.3). The matrix tests and their power parameter come from the local
chamber construction in the Library.

Use the ambient `PairedAction`, the block shapes $B,T$ and the bases
$W_j$ of [the geometric comparison](LocalPrincipalPairedCut.md). Assume
that both geometric Levi images are detected by the corresponding block
Levis, and that the descents and orbit charts give `LeviModel` on both
sides. The rational matrix representations must agree after scalar
extension with the geometric ones, using the basis $W_j$ on ordinary
label $j$. The two coefficient fields may differ. Their topological
embeddings into the geometric field send the chosen units $x,y$ to the
same unit $\pi$, fixed by the coefficient action and of norm below one.

Write $w_q=\operatorname{length}(B)-1-2q$ with indices starting at zero.
The conclusion supplies geometric weight matrices with values $p\theta(p)$
in the source representation and $W_j^{-1}\rho(p) W_j$ in the ordinary
representation. The ordinary weights $v$ realize the paired profile of
$w$ on $T$. At scale $\pi^k$, take the chamber for $w$ on the source and
that for $v$ at each ordinary label. Their rational preimages satisfy
`MatrixPowers` with respective block scalars $x^{w_q}$ and $y^{2v_q}$.
For every $k>0$ these are geometric chambers and the ambient images of
the rational preimages satisfy `PinnedChambers`. The result includes
cuts with no ordinary labels. It leaves the fixed block model, central
elements realizing the scalars, and measured `CentralRay` condition to
the realization of the matching.
