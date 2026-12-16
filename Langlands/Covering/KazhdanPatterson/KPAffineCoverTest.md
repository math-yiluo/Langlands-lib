# Affine elliptic supercusp tests on tame covers

`kpAffineCoverTest` proves `KPAffineCoverTestStatement`. Let $F$ be a
characteristic zero nonarchimedean local field and $k$ its residue field.
Consider a topological group given by a central cocycle on $\mathrm{GL}_{m+1}(F)$
with continuous projection $p$ and kernel killed by $n$, where $n$ is nonzero
in $k$. Let $S$ be a compact open subgroup projecting onto the Iwahori radical
$I^+$. For a uniformizer and nontrivial additive and multiplicative characters
of $k$, pull back `kpAffineEllipticTest` along $p$ on $S$ and extend it by zero.
The resulting Schwartz–Bruhat test takes the value $1$ somewhere and satisfies
`IsCoverSupercuspForm` and `HasVanishingNonEllipticCoverOrbitalIntegrals`.
Every point of nonvanishing belongs to $S$ and projects to a regular elliptic
element. The projection on $S$ may have a kernel.

## Proof

This adapts the translation argument in `AffineGeneric.TestFunction` to the
multiplicative average of `KPAffineEllipticTest`. The support and the value $1$
follow by projection, using the selection set for coordinate product $1$.
Conjugacy invariance of regular ellipticity on the base gives the orbital
integral assertion.

Fix the two translates $x,y$ in a constant term along a subgroup $N$ projecting
bijectively onto a proper standard block unipotent radical. Given a parameter
$r$ of nonzero weight in the average, all its coordinates are nonzero. Choose
$t$ with $\psi(t)\ne1$. By `exists_unipotent_affineForm_eq` we can take $v\in N$
such that $p(xvx^{-1})\in I^+$ and its affine form for $r$ equals $t/n$.
Lift this projection to $S$. Its $n$-th power agrees with $xv^nx^{-1}$ since
the kernel is central and killed by $n$. Thus $xv^nx^{-1}\in S$, and the affine
form of its projection equals $t$. Left translation by $v^n$ on $N$ acts on
each summand evaluated at $xuy$ by a scalar, and on the chosen one by $\psi(t)$.

The finite sum has integral zero by induction. Subtract $\psi(t)$ times the sum
from its translate to eliminate the chosen term. If the original integral were
nonzero, both the sum and its translate would be integrable. The new integral
would equal $1-\psi(t)$ times the original by left invariance, contradicting the
induction hypothesis. This argument needs no separate integrability assumption
on the individual terms.
