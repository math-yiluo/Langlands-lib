# Haar volumes in exponential coordinates

`ExponentialVolumesStatement` is a local calculation for the orbital measures
in the generic packet argument of AGIKMS, Theorem D.1.2 and Appendix D.3.
It generalizes the small subgroup calculation in `SplitOrbitPatchProof`.

Let \(Y\) be a finite dimensional space over a complete nonarchimedean local
field \(F\) of characteristic zero with ultrametric norm. Embed \(Y\) linearly
and topologically into a finite dimensional complete normed \(F\)-algebra
by \(i\). Let \(G\) act on \(Y\) and let \(\rho\) be a monoid homomorphism
from \(G\) to the algebra. Suppose an open partial homeomorphism \(e\) from
\(Y\) to \(G\) takes zero to one and satisfies
\(\rho(e(z))=\exp(i(z))\) on its source.

Fix \(x\) with \(i(x)\) nilpotent. Assume that the action at \(x\) is
conjugation through \(\rho\) and that \(i(dz)=[i(x),i(z)]\) for a linear
endomorphism \(d\) of \(Y\). Write \(H=G_x\). Give \(G\) and \(H\)
bi-invariant Borel Haar measures \(\mu,\nu\), and fix a compact open
additive subgroup \(L\) of \(Y\).

There are positive scalars \(a,b\) such that for every sequence of nonzero
scalars \(t_n\) tending to zero, eventually \(K_n=e(t_n L)\) is a compact
open subgroup and
\[
 (a\mu)(K_n)=r(t_n)^{\dim_F Y},\qquad
 (b\nu)(H\cap K_n)=r(t_n)^{\dim_F\ker d}.
\]
Here \(r\) is `dilationRadius` and the equalities use real volumes cast to
the complex numbers. The constants are chosen before the sequence.
