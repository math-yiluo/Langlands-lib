# Compact translates of local exponential representatives

The proof of `compactFlagSections` first constructs a factorization near
the identity from $\mathfrak g=W+\mathfrak p$. Choose a complement to
$W\cap\mathfrak p$ inside $W$. Apply the two-factor exponential coordinates
of `IsExpLieAlgebra.exists_exp_mul_exp` to this complement and $\mathfrak p$.
On an open neighborhood $O$ of $1$ in the algebra, there is a $C^1$ map
$\alpha$ into $W$ such that any group element in $O$ can be written as
$\exp(\alpha(y))p$ for some $p\in P$.

First use this construction with $W=\mathfrak k$. The set $KP$ is open
in $G$ since at $kp$ the condition $k^{-1}yp^{-1}\in O$ suffices for
$y\in KP$. It is also closed. It is the projection onto $G$ of the closed
set of pairs $(k,y)\in K\times G$ with $k^{-1}y\in P$, and $K$ is compact.
Consequently $KP$ contains the identity component.

Now use the construction with the given $W$. Shrink $O$ to an open
neighborhood $U$ on which $\alpha$ takes values in the closed ball of
radius one about $\alpha(1)$. This ball is compact by finite dimensionality.
Cover $K$ by finitely many left translates $kU$ with $k\in K$. Write the
base point as $g=qp$ with $q\in K$, $p\in P$, and choose $k$ so that
$k^{-1}q\in U$. Then $y\mapsto\alpha(k^{-1}yp^{-1})$ has the required
regularity and bound at $g$. Near $g$ in $G$, the local factorization of
$k^{-1}yp^{-1}$ gives the claimed factorization of $y$ with this fixed $k$.
