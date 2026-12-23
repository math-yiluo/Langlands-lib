# The global half quadratic phase

Waldspurger, *Le lemme fondamental implique le transfert* (1997), §1.1,
p. 154, uses the Weil constant of the pairing on the Lie algebra.
In §10.11, p. 229, the products of these constants for the two rational
forms are both one. `AdelicPhaseStatement` is the global integral identity
behind this step, formulated in rational coordinates before separating
the places. The identity is derived here for an arbitrary nonsingular
symmetric matrix \(B\) over a number field \(k\).

Use a continuous nontrivial unitary character \(\psi\) of the adeles
trivial on \(k\). Put \(b(x,y)=\psi(xB y^t)\) and
\(q(x)=\psi(xB x^t/2)\). `halfPhase` uses the image of \(1/2\) from
\(k\). As in [the Lie Fourier transform](Poisson.md), `gramFourier`
uses the positive sign and the Haar measure \(dx\) of covolume one for
the rational row lattice. In row notation it evaluates the ordinary
adelic Fourier transform at \(yB\). Symmetry of \(B\) gives the kernel
\(b(x,y)\).

For every adelic Schwartz–Bruhat function \(f\) the statement asserts
absolute convergence on each side and the equality
\[
 \int_{\mathbb A_k^n}\widehat f_B(x)q(x)\,dx
   =\int_{\mathbb A_k^n}f(x)q(x)^{-1}\,dx .
\]
Compactness of \(\mathbb A_k/k\) is explicit. The identity has no
restriction on the archimedean places. Writing it as a product of local
integrals, identifying the local constants and arranging a nonzero test
integral are further steps in the product formula.
