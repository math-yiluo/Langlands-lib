# Counting overlaps in a local change of variables

`localJacobianVolumeBound` proves `LocalJacobianVolumeBoundStatement`
by first estimating the weighted measure of Borel pieces in a small
neighborhood of each point, then summing over disjoint pieces.

At $x\in S$, choose $a$ strictly between $w(x)$ and
$C|\det D\psi(0)|$. The latter determinant is nonzero, so the inverse
function theorem gives a neighborhood of zero on which $\psi$ is
injective. Shrink to an open neighborhood $W$ where $\psi$ is
differentiable, $a\le C|\det D\psi|$, the relation and target constraints
hold, and the source measure bound applies. This uses continuity of the
derivative at zero. Choose an open neighborhood $U$ of $x$ inside
$\varphi(W)$ with $w<a$ on $U$.

For any Borel $T\subseteq U$, let $A=W\cap\varphi^{-1}(T)$. Then
$\varphi(A)=T$, and the Jacobian formula on $A$ gives
$$
 (w\mu)(T)\le a\mu(T)\le aK\nu(A)\le CK\nu(\psi(A)).
$$
The image $\psi(A)$ is measurable. Every $y$ in it has a related point
in $T$, since $y=\psi(t)$ for some $t\in A$ and $\varphi(t)\in r(y)$.

By second countability take a countable subcover and subtract all earlier
open sets from each member. The resulting disjoint Borel sets $T_n$
still cover $S$. Write $V_n$ for the measurable images just obtained.
For fixed $y\in B$, any finite collection of indices with $y\in V_n$
injects into $r(y)$ by choosing a related point in each $T_n$. The sum
of the indicators of the $V_n$ is therefore at most $N$ on $B$ and
vanishes outside $B$. Integrating that sum gives
$\sum_n\nu(V_n)\le N\nu(B)$. Countable subadditivity and the local
estimates give the asserted bound.
