# Positive triangular coordinates in a real cover

Let $A=\mathbb R^m$, let $N$ be the real upper unitriangular group, and put
$a(t)=\operatorname{diag}(\exp t_i)$. A `RealTriangularLift m G` consists of
a continuous homomorphism $p:G\to \mathrm{GL}_m(\mathbb R)$ and a continuous
lift $b(t,u)$ of $a(t)u$, preserving the identity and the multiplication law

$$ b(s,v)b(t,u)=b(s+t,a(-t)v a(t)u). $$

The order follows the real Haar coordinates of `RealLocalIwasawaHaar`. In
particular, `inv_mul_lift` expresses $b(s,v)^{-1}b(t,u)$ at parameter $t-s$
with a left translate of $u$.

`exists_of_covering` constructs the lift whenever $G$ is a topological group
and $p$ is a covering map. In upper entry coordinates the parameter space is
Euclidean. Lift the base parametrization from $(0,1)$ with initial value $1$.
For a fixed left factor, both sides of the multiplication law lift the same map
on the connected parameter space and agree at the identity.

`coordinates` uses the real Iwasawa decomposition of `RealIwasawa`, conjugating
its unipotent factor to move the diagonal to the left. It recovers $(t,u)$ from
$a(t)u k$ for every orthogonal $k$. Applied after $p$, this gives a continuous
left inverse of $b$, hence a closed embedding for Hausdorff $G$. The identity
`lift_kpart` identifies the remaining factor after projection.
