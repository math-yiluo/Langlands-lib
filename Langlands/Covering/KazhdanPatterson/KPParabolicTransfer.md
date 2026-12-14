# Simultaneous parabolic transfer on the Lie algebra

Let $A$ be a finite-dimensional semisimple algebra over a nonarchimedean local field of characteristic zero, with its module topology. Let $M$ be the centralizer of an idempotent. Fix Haar measures on the two unit groups. For a finite-dimensional algebra $B$ write $\Delta_B(X)$ for `kpLieDelta`, the square root of the modulus of the distinguished adjoint coefficient.

`kpParabolicTransfer` provides a single transformation $T$ of Schwartz–Bruhat tests on $A$ to such tests on $M$. For $X\in M$ regular in $A$, use right-invariant Haar measures on the stabilizers that correspond under the inclusion and compatible quotient measures. If the ambient orbital integrals converge on all tests, then the Levi integrals do as well, and for every test $f$ one has
$$
\Delta_M(X) O_X^M(Tf)=\Delta_A(X) O_X^A(f).
$$

Choose a compact open Iwasawa factor using `idempotentParabolicIwasawa` and fix an additive Haar measure on the upper corner. Average $f$ by compact conjugation, integrate over the upper corner and divide by the factorization scalar $c$ of `kpParabolicFactorization_exists`. These choices precede the choice of $X$. By `kpMapParabolicOrbit` the pushforward before dividing has scalar $c$ times the upper adjoint modulus. The parabolic orbital integral theorem gives convergence and the same factor for the unscaled constant term. `kpLieDelta_idempotent` takes square roots in `adjointEtaAbs_idempotent` to absorb the remaining modulus into the ambient discriminant.
