# Change of character, pairing and Haar measures

Let $P,Q$ be [analytic kernels](Analysis.md) on the same rational Lie algebra. Write $B,\psi$ and $B',\psi'$ for their data. `KernelChangeStatement` asserts the existence and uniqueness of the linear automorphism $\tau$ satisfying
$$
\psi'(B'(v,w))=\psi(B(v,\tau w)).
$$
It commutes with rational conjugation, takes regular semisimple elements to regular semisimple elements with the same stabilizer and restricts to an automorphism of each regular Cartan $\mathfrak t_x$.

Write $D=|\det\tau|_F^{1/2}$, $r(x)=|\det(\tau|_{\mathfrak t_x})|_F^{1/2}$ and $\delta(x)=|D^{\mathfrak g}(x)|_F^{1/2}$. At regular $x$ the assertion gives
$$
dZ'_x=r(x)dZ_x,\qquad r(x)\delta(\tau x)=D\delta(x).
$$
Here $dZ_x,dZ'_x$ are the **self-dual** measures on the Cartan. Suppose the group measures on the tori satisfy $dt'_x=c(x)dt_x$ with $c(x)>0$. For regular $x,z$ the asserted pointwise identity is
$$
\widehat i_Q(x,z)=\frac{c(z)r(x)}{c(x)r(z)}\,\widehat i_P(\tau x,z).
$$
The ambient group Haar measures can be arbitrary. Scaling one of them multiplies both orbital integrals in its kernel expansion by the same scalar.

## Reading the normalization

This is a derived version of J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §3.2 pp. 163–164, with the Cartan measures of §1.1 pp. 153–154 recomputed for the two forms. The displayed coefficient on p. 163 contains the factor $r(x)$ alone. With fixed torus Haar measures this gives the coefficient of the transformed kernel **measure** relative to the original $dZ_z$,
$$
\widehat i_Q(x,z)\,dZ'_z = r(x)\widehat i_P(\tau x,z)\,dZ_z.
$$
Passing to the density relative to $dZ'_z$ divides by $r(z)$. Indeed the [test transform](Fourier.md) contributes $D$, the change from $x$ to $\tau x$ in the orbital integral contributes $\delta(x)/\delta(\tau x)$, and their product is $r(x)$. The two quotient measures contribute $1/c(x)$ on the transformed side and $1/c(z)$ under the integral. For a torus with unchanged group measures $r(x)=r(z)=D$, so the formula simply changes the phase to $\psi(B(\tau x,z))$.
