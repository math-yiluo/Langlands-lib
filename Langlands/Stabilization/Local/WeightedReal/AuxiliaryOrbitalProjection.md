# Stable representatives on the auxiliary orbital image

`AuxiliaryOrbitalProjectionStatement` states the orbital case of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), V.2.1 (6), pp. 496–497. It restricts both the starting distribution
and the stable representative to the span of orbital integrals upstairs.
The full space in (6) also involves transfer.

Let $J\to H$ be the real auxiliary extension, with central inclusion $i$ of
$C$, and use coherent stable data $S$. The compact tests upstairs use the
trivial character and the same measures as $S$. The statement assumes the
regular orbital theorem, the central average theorem, the real adjoint fibre
statement for the derived group of $J$, and integrability for the given
neutral centralizers. It uses the real Lie group structure on $J(\mathbb R)$.

For Haar measure $dc$ on $C(\mathbb R)$ the test map $a$ onto the auxiliary
tests and the projection $P$ from `realOrbital` to their algebraic dual satisfy
$$
a(f)(y)=\int S.\chi(c)f(i(c)y)\,dc,\qquad
P(\delta)(a(f))=\int S.\chi(c)\delta([f(i(c)\,\cdot)])\,dc.
$$
Here $[\ ]$ denotes the compact invariant quotient. In II.1.10 (4)–(5),
pp. 214–215, the averaging weight is $S.\chi=\lambda_\natural$ and
$a(f)(i(c)y)=\lambda_\natural(c)^{-1}a(f)(y)$. The character argument of
`centralCoefficient` on the image of $C$ is therefore $\lambda_\natural^{-1}$,
since that definition inverts its argument to form the weight.

The projected form $P(\delta)$ kills every auxiliary test with vanishing
regular stable sums if and only if there is an orbital form $\varepsilon$
with $P(\varepsilon)=P(\delta)$ which kills every compact test with vanishing
regular stable sums. These are respectively `AuxiliaryRegularSumsVanish` and
membership in `regularSumKernel`. Thus stability in the image can be tested
directly on auxiliary tests, including tests whose compact lifts need not
belong to the compact stable kernel.
