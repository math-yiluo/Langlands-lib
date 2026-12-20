# Cayley charts for simultaneous isometries

`IsometryChartStatement` works over a nontrivially normed field $F$ of
characteristic zero, with a complete normed $F$-algebra $A$ and a proper
ultrametric normed $F$-space $V$. Fix an additive map $\sigma:A\to A$
preserving the identity and reversing multiplication. Let $b_j\in A$ be
a family of elements. Suppose a second countable Hausdorff topological
group $G$ embeds topologically into $A$ by a monoid homomorphism $\rho$,
and on some neighborhood of $1$ its image is defined by the equations

$$\sigma(z)b_j z=b_j\quad\text{for every } j.$$

Suppose also that the image of a continuous linear map $i:V\to A$ with
continuous linear left inverse is exactly the space of solutions to

$$\sigma(x)b_j+b_jx=0\quad\text{for every }j.$$

Then there exists an open partial homeomorphism $e$ from $V$ to $G$
taking zero to the identity, satisfying `LocalHaarChart e` and the Cayley
equation $\rho(e(y))(1-i(y))=1+i(y)$ near zero.

This construction supports the orbital scaling in AGIKMS
(arXiv:2410.13504v3, Appendix D.3, pp. 183–184). For example, one can
express a centralizer inside a matrix isometry group by preserving two
forms. When $b$ is invertible and $z$ preserves $b$, preservation of
$bX$ is equivalent to commuting with $X$. The local image hypothesis
allows for a determinant condition that holds automatically near the
identity. The statement leaves verification of this hypothesis for each
group to its application.
