# Transporting regular parameter patches to the slice

`Descent.slice_bound` estimates the additive volume inside an open subset $U$ of a Lie subalgebra
$H\subseteq L$. Assume that the ambient centralizer of every $w\in U$ lies in $H$, and that
$\Delta_L(w)=d\Delta_H(w)$ there with $d>0$, where $\Delta$ denotes the half-discriminant factor.
Assume also that automorphisms fixing $Z(H)$ pointwise restrict to automorphisms of $H$ fixing
its centre pointwise. Given the uniform saturation bounds on $U$ for abelian subspaces of $H$,
the conclusion bounds the volume in $U$ of the **ambient** saturation of an admissible patch $B$
of an abelian subspace $T\subseteq L$ by $C\delta\nu(B)$, with $\Delta_L|_B=\delta$.

For one automorphism $a$ with $aT\subseteq H$, form $S=aT$ inside $H$. Transport the parameter
measure by the linear homeomorphism $T\to S$. Restrict the transferred patch to points which
can be moved into $U$ by a Lie automorphism of $H$ extending to $L$. This is an open condition,
a union of open inverse images. Each point has adjoint kernel $S$ in $H$ by conjugacy and
intersection with $H$. The half-discriminant in $H$ is $\delta/d$ on this restriction. Indeed,
move the point into $U$, use the relation there, and use invariance in both algebras. The extension
condition ensures invariance in the ambient algebra. The bound for $S$ then controls the part
obtained from $a$ followed by these automorphisms fixing the centre of $H$ pointwise. The constant
absorbs $1/d$, and the restricted parameter volume is at most $\nu(B)$.

If there is no point with adjoint kernel $T$ and nonzero discriminant, every admissible patch
is empty. Otherwise choose the finite list in `Descent.finite_representatives`. Suppose
$w=e(t)\in U$ with $t\in B$. The ambient centralizer of $w$ is $eT$, so $Z(H)\subseteq eT\subseteq H$.
Choose a representative $a$ whose inverse agrees with $e^{-1}$ on $Z(H)$. Then $ea^{-1}$ fixes
$Z(H)$ and restricts as required. Consequently $w$ belongs to the part just estimated for $a$.
Finite subadditivity gives the claim without a disjointness assumption on the parts.
