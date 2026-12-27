# Detection by a separating family of compact kernels

Arthur, *A stable trace formula I*, §3, pp. 45–46, (3.11)–(3.12),
and §10, pp. 144–146, Proposition 10.7, motivate the question of which
ordinary tests suffice to compare inducing weights. This module supplies
a sufficient condition for the detection hypothesis of `KernelCover`.
The condition and argument are derived here.

## Pointwise algebra and approximation

Let $V$ be the complex span of $k_i\in C_c(G,\mathbb C)$ on a
topological space with a group structure. `KernelAlgebra` requires
that $V$ separate points, be closed under pointwise products and
complex conjugation, and contain a function nonzero at $1$.
The conjugation here has no inversion of the variable.

For $u\in V$, restrict $V$ to the compact closed support of $u$
and adjoin the constants. This is a unital star subalgebra separating
points. Complex Stone–Weierstrass gives a uniform approximation of any
restricted $f\in C_c(G,\mathbb C)$ by $c+a$ with $a\in V$.
Multiplying by $u$ gives $g=cu+au\in V$ satisfying
$$
 |f(y)u(y)-g(y)|\leq\varepsilon |u(y)|
$$
on the whole space, since both sides vanish off the support.

## From integrals to the identity

Assume $G$ is locally compact Hausdorff with its Borel measurable
structure and $dg$ is finite on compact sets and positive on nonempty
open sets. For a continuous scalar function $\phi$ suppose that
$\int g\phi\,dg=0$ for all $g\in V$. Choose $u$ nonzero at $1$.
The approximation bounds $|\int fu\phi\,dg|$ by
$\varepsilon\int |u\phi|\,dg$ for every positive $\varepsilon$.
Thus the integral vanishes. `UnitaryOrbit.mem_of_integrals` applied
to the zero subspace of $\mathbb C$ gives $u(1)\phi(1)=0$.

With second countability, if every $\pi(k_i)$ vanishes in a
`UnitaryClass`, linearity puts $V$ in the kernel of the integrated
action for the same $dg$. Pairing with a nonzero vector $x$ shows
that $\phi(y)=\langle x,\pi(y)x\rangle$ satisfies the preceding
hypothesis, contradicting $\phi(1)=\|x\|^2$.

`UnitaryExpansion.kernelCover_of_algebra` applies detection to the
underlying domain kernels before central projection. It still requires
`LevelKernel` data, an almost everywhere rank bound for each kernel,
measurability of projected test transforms and continuity along proper
inducing axes. Existence of such a family and the endoscopic comparison
itself remain separate questions.
