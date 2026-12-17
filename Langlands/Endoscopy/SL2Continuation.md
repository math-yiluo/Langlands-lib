# The unnormalized SL₂ intertwiner as a meromorphic family

AGIKMS v3, §2.7, p. 58, takes the meromorphic continuation of the
unnormalized intertwining integral. The following rank-one subtraction
formula implements the continuation for a p-adic field, a unitary character
$\chi$ and an additive Haar measure $dx$. Put $u(x)=\widetilde w^{-1}n(x)$.

Let $k_s$ be the right translate by $u(0)$ of the chart test attached to
$1_{\mathcal O}$. Thus $k_s(1)=1$. Write
$A=\int_{\mathcal O^\times}\chi(x)\,dx$. Define `regularizedJ` by

$$
J_0(s)f(g)=L(s,\chi)^{-1}
 \int_F\big(f(u(x)g)-f(g)k_s(u(x))\big)\,dx+ f(g)\chi(-1) A.
$$

The difference comes from a section vanishing at the identity. The
correction term comes from the substitution in `SL2Change` at $b=0$ and
`PadicAbelian.zeta_additiveLattice` at lattice level zero. For ramified
$\chi$ the integral $A$ is zero. The reciprocal Euler factor is entire,
including the zeros at poles of $L$. `continuedJ` is the product $L J_0$,
used as a meromorphic representative. Its assigned value at a pole need
have no interpretation as the value of an integral.

`ContinuationStatement` asserts compact test support of the difference,
absolute convergence and agreement of the original intertwiner with
`continuedJ` on $\Re s>0$, and the existence of actual representation
intertwiners $I(s,\chi)\to I(-s,\chi^{-1})$ for the original integral there
and for $J_0$ everywhere. On holomorphic families the output of $J_0$ is a
holomorphic family after reindexing by $-s$, and `continuedJ` is pointwise
meromorphic. The statement is internal to this construction and this file
contains no proof of it.
