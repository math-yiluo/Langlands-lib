# The norm into the full twisted centralizer

For a strongly regular $p$ write $Z$ for its full twisted centralizer.
This module bounds the kernel of $j_*:H^1(F,Z)\to H^1(F,T)$ for an
[enclosing torus](CentralizerTorus.md) $j:Z\to T$. The kernel arises in
separating rational classes for the inversion of Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.4.9, pp. 91–92.
The bound is a consequence of a norm construction on commutative group
schemes.

Let $f$ be the [restriction](TorusRestriction.md) to $T$ of the twisted
adjoint action $a=\operatorname{Int}(p)\circ\alpha$. On points the
endomorphism `norm` is $t\mapsto\prod_{i=0}^{n-1}f^i(t)$. On morphisms it
is the sum of these iterates. When $f^n=1$, composing with $f$ shifts the
sum without changing it. Consequently its composite with $T\to G$ is
fixed by $a$. The representing property of $Z$ produces `toCentralizer`,
a map $N:T\to Z$ with $j\circ N$ equal to this norm. On $Z$ each iterate
is the identity, so $N\circ j$ is the $n$th power map by cancellation
of the inclusion.

`map_norm` identifies $N_*j_*(y)$ with $y^n$. The proof checks the
power map directly on locally constant cocycles, using the product of
values to evaluate the sum of homomorphisms. In particular the formula
also holds when $Z$ is disconnected.

For connected reductive $G$ with $\alpha$ of finite geometric outer
order, `kernel_pow` shows that $y^n=1$ for every $y$ in the kernel
whenever $a^n$ is geometrically inner. Indeed that condition implies
$f^n=1$. By writing $a^n$ as $\alpha^n$ followed by inner conjugation,
`kernel_pow_of_innerPower` gives the bound whenever $\alpha^n$ itself
is geometrically inner. Taking $n=1$ proves `injective_of_inner`.
