# Entire sections and holomorphic Whittaker evaluation

`Langlands.Endoscopy.SU21.EntireSectionStatement` formulates the
holomorphic continuation of the Whittaker integral used by Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §2.7,
p. 60, before Proposition 2.7.4 and at the start of its proof.
The registered source is `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

For a quadratic extension $E/F$ of characteristic-zero nonarchimedean
local fields with the module topology, fix unitary $\chi,\mu$.
`IsEntireSection` requires $f_s\in I(s,\chi,\mu)$ for every complex $s$,
with each $s\mapsto f_s(g)$ entire. The function $g\mapsto(s\mapsto f_s(g))$
must be locally constant, so the neighbourhood on which it is constant
works for every $s$ at once. This is the smooth dependence in the group
variable used here to state continuation on the varying induced spaces.

The first assertion asks that each vector at any given parameter be the
value of such a family. The second gives an entire family with any fixed
Schwartz–Bruhat tensor on the open cell. The third concerns arbitrary
additive Haar measures on $E$ and the trace-zero line, a nontrivial
continuous unitary additive character $\psi_E$, and $u$ with
$\psi_E(u)\ne 1$. On every entire family, the function

$$s\longmapsto \operatorname{regularWhittaker}(\psi_E,dx,dy,u,f_s)$$

is entire and equals the convergent iterated integral on $\Re s>0$.
This expression uses the difference of two right translates defined in
`SU21.Whittaker`. Uniform local constancy is motivated by the need to
control its support near the closed Bruhat cell for all $s$.
