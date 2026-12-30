# Arithmetic support of the proper Levi remainder

Fix a simple stage $G$, the arithmetic source $S$ for a target $T$, an
ordinary Levi model $H$ and a joint display $J$ at a level $L$. At a radius
$t$ and a transferred class $a$, a proper selection means that at least one
proper regular class has a nonempty selected inducing set in the fibre.
`ResidualInducing` requires each fibre with such a selection to admit
`LeviBlocks` data $s,r$ at $(t,a)$, with

$$
 r = S.j(b) + (v+v^\vee).
$$

Here $b$ is a finite set of fixed blocks satisfying `T.Fits S.seed`,
$S.j(b)$ denotes its embedded multiset, and $v$ can be empty. The GL
part $s$ has positive degree. `LeviBlocks` includes the degree and
duality conditions and the reading of both archimedean and unramified
data. This is an existence assumption at the fibre. It does not require
an identification of each individual inducing space.

`ResidualSupportStatement` also assumes lower-rank support, separation,
rigidity and the ordinary inducing rule. If $a=G.P.c(\psi)$ and a proper
selection exists, then $S.\mathrm{Proper}(\psi)$ and $t=G.P.t(\psi)$.
When either condition fails all proper selections there are empty and the
proper Levi remainder vanishes on every test at $L$.

This internal consequence of `HeckeBlocks` and `EllipticSupport` connects
ordinary induction to the arithmetic partition in `DiscreteRange` used
for Arthur, §1.5, Theorem 1.5.2 and Mok, arXiv:1206.0882v5, §2.5,
Theorem 2.5.2. It does not supply the residual arithmetic input or assert
vanishing of the discrete part.
