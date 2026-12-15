# Triangular representatives of elliptic centralizer cosets

Consider a topological group identified by $e$ with $\mathrm{GL}_2(\mathbb R)$. Suppose $p^{-1}e(x)p$ has equal diagonal entries and opposite off-diagonal entries with nonzero upper entry. Its centralizer consists of the invertible complex scalar matrices, characterized by `IsComplexScalar`. This follows by comparing the two entries of the first row of the commutator equation.

`frameMatrix` sends $(u,t)$ with $u\ne0$ to $Q(u,t)$ with rows $(u,t)$ and $(0,1/|u|)$. Every invertible real matrix $g$ with rows $(a,b)$ and $(c,d)$ admits a representative of this form modulo left multiplication by complex scalars. In `exists_scalar_frame` take
$$u|u|=(a^2+c^2)/\det g,\qquad t|u|=(ab+cd)/\det g.$$
Then $gQ(u,t)^{-1}$ is a complex scalar by direct multiplication. The first equation has a nonzero solution by taking a signed square root. If two frames differ by a left complex scalar, comparing entries gives equality of their signed squares, hence of the first coordinates and then of the second coordinates.

Thus `ellipticCoset` sending $z$ to the coset of $e^{-1}(pQ(z))$ is a continuous bijection onto the left quotient by the centralizer of $x$. Multiplication of frame matrices implements the required right translations. `integral_ellipticQuotient` applies `integral_frame_height` to obtain one constant for all continuous functions of the form $\varphi(bH(z))$ off the minimum height, for measurable $\varphi$ and $b>0$. Multiplying the quotient integral by $b$ gives that constant times the integral of $\varphi$ on $(b,\infty)$.
