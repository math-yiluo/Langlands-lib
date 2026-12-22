# Class of the transporter torsor

This is the nonabelian cohomology step in Kottwitz, *Stable trace
formula: elliptic singular terms* (1986), §6.2, pp. 381–382. Write
$B=\bar F\otimes_F\mathbb A_F$. The chart fixes the embedding of the
reference centralizer. In the application $D=G_{\rm sc}$, the map
$d:D\to G$ acts by conjugation, $y=\psi(\gamma_0)$, and $I=I_1$ is the
centralizer of $\gamma_0$ in $(G_0)_{\rm sc}$.

`TransporterChart` specifies an injection $i:I(B)\to D(B)$ onto the
stabilizer of $y$ under this action, identifying diagonal points in
its image with the diagonal of $I$. `IsLift` requires a diagonal
$u_\sigma\in D(\bar F)$ satisfying
$$
\sigma(y)=d(u_\sigma)y d(u_\sigma)^{-1},\qquad
\sigma(i(t))=u_\sigma i(\sigma(t))u_\sigma^{-1}.
$$
For $\gamma\in G(\mathbb A_F)$, take a transporter $g\in D(B)$ with
$d(g)\gamma d(g)^{-1}=y$. The Galois action in these coordinates is
$g\mapsto u_\sigma^{-1}\sigma(g)$ modulo the diagonal centre. The right
action of $t$ takes $g$ to $i(t)^{-1}g$. Thus the left cocycle for the
torsor has values represented by
$$
i(t_\sigma)=g\sigma(g)^{-1}u_\sigma.
$$
`HasClass` requires a locally constant cocycle in the adelic central
quotient with these representatives. The lifts in this relation can
be chosen separately at each $\sigma$.

`TransporterClassStatement` assumes a simply connected semisimple $D$,
a connected reductive $G$, a locally constant choice of lifts and a
nonempty transporter set. It asserts existence and uniqueness of this
class, and that it lies in the image of `diagonalH1` if and only if
some element of $D(\mathbb A_F)$ carries $\gamma$ to a rational point
of $G$. The statement isolates the chart calculation. It leaves the
construction of the chart and the nonemptiness hypothesis separate,
as well as the passage from this class to the character in §6.5.
