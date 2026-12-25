# Computing the regular slice by a quotient coset

`Langlands.Endoscopy.Tempered.sectionSlices` proves
[`SectionSlicesStatement`](SectionSlicesStatement.md).
Use the notation of the statement and fix a regular point $z_r$.

Choose a compact open neighborhood $V$ of $z_r$ inside the domain of the
local conjugacy assertion, using local compactness and the clopen basis.
Set $U=K\cdot V$. The image of $K\times V$ is compact, and the translates
of $V$ exhibit it as open. Being compact in a Hausdorff space, $U$ is also
closed. If $\eta(b)\in V$, then on the fiber $\chi=b$
membership in $U$ is equivalent to membership in $K\cdot\eta(b)$. Indeed,
a point of $U$ is a translate of some $v\in V$ with the same invariant,
and the local assertion applies to $v$. The reverse inclusion uses
$\eta(b)\in V$.

Apply this first with $\eta(b)=z_r$, then for large $n$ with
$\eta(b)=u_n(g^{-1}\cdot x_j)$. Since the action commutes with dilation
and $u_n$ acts injectively, distinctness of orbits excludes all other
indices within each family. On the orbit of $x_j$ the condition is
$$
 u_n(d^{-1}\cdot x_j)\in U
 \quad\Longleftrightarrow\quad
 d^{-1}\cdot x_j\in K\cdot(g^{-1}\cdot x_j).
$$
The right side means that the class of $d$ modulo the stabilizer $H$
lies in the image of $gK$ in $H\backslash G$. The regular case uses the
same coset calculation with $g=1$. In particular its pulled back indicator
integrates to the real measure of that image, viewed in $\mathbb C$.

By `measureReal_conjugateIntersection_mul_cosetImage` the product of
the stabilizer intersection mass and the quotient volume is $\mu(gK)$,
which is $\mu(K)$ by left invariance. For the regular term this gives
$cm=\mu(K)\ne0$. For the moving term it gives $aR^nc$ times the slice
volume equal to the same $\mu(K)$. Cancelling $c$ proves the formula.
