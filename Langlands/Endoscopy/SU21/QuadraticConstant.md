# The quadratic induction constant

`Langlands.Endoscopy.SU21.QuadraticConstantStatement` relates the two
conventions for the induction constant in Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets
of classical groups*, arXiv:2410.13504v3, §1.7 p. 25, §2.6 p. 52 and
§2.7 p. 62, source `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The formulation in the virtual representation group is derived from
induction of the trivial character of an index-two subgroup.

Take finite intermediate fields $F\subset E$ in the common closure of a
$p$-adic field $K$, with $[E:F]=2$. Use any reciprocity family and epsilon
assignment satisfying `NonabelianSystem.IsSystem` on this closure. Suppose
$\eta$ is the quadratic character of $F^\times$ with kernel
$N_{E/F}E^\times$ (`IsNormSign`). The first assertion is the equality
of virtual Weil classes
$$
\operatorname{Ind}_{W_E}^{W_F}\mathbf{1}=\mathbf{1}+[\eta],
$$
where the character on the right is pulled back by reciprocity.

Let $\psi$ be a nontrivial unitary additive character of $F$ and put
$\psi_E=\psi\circ\operatorname{Tr}_{E/F}$. Take additive Haar measures
$dx,dz$ self-dual for these respective characters. `SelfDualOn` uses the
canonical local field topology and its Borel measurable space. The second
assertion identifies `towerLambda` with `quadraticLambda`, namely
$$
\frac{\epsilon_F(1/2,\operatorname{Ind}_{W_E}^{W_F}\mathbf{1},\psi,dx)}
     {\epsilon_E(1/2,\mathbf{1},\psi_E,dz)}
 =\epsilon_F(1/2,\eta,\psi,dx).
$$
The normalization uses the central value $1$ of the trivial character's
local constant for a self-dual measure on each field. There is no
unramified hypothesis.
