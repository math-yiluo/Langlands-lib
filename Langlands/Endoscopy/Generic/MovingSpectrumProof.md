# Proof of the spectral bound on the moving directions

`movingSpectrum` proves [`MovingSpectrumStatement`](MovingSpectrum.md).
In the proof of Proposition 4.8(a), Varma compares the eigenvalues of the
adjoint action with those of the twist. For an involution the moving
eigenvalue of the twist is $-1$, at distance $\|2\|$ from $1$. The lemma
derives the corresponding bound for an invariant block of conjugation
from a bound on the roots of any polynomial annihilating the acting
element. Only the space on which $D$ acts must be finite-dimensional.

Extend scalars to $K$. Injectivity of $i$ persists since its linear left
inverse extends as well. For a root $z$ of the characteristic polynomial of
$D$, choose an eigenvector over $K$. Its image $Z$ under the extended $i$
is nonzero. Write $U=1\otimes u$ and $p$ for the image of $q$ in $K[X]$.
The intertwining relation extends by linearity on pure tensors and gives
$(zU)Z=ZU$. We also have $p(U)=0$.

Set $r(X)=p(zX)$. A common root $y$ of $p$ and $r$ would satisfy
$p(y)=p(zy)=0$. Since $\|y-1\|<\|2\|\le 1$, we have $\|y\|=1$. The
ultrametric inequality applied to $(z-1)y=(zy-1)-(y-1)$ would then give
$\|z-1\|<\|2\|$.

If this bound fails, the two polynomials therefore have no common root.
Since $K$ is algebraically closed, they are coprime. Polynomial induction
on the intertwining relation gives $r(U)Z=p(zU)Z=Zp(U)=0$. Evaluating a
Bézout identity $sp+tr=1$ at $U$ and multiplying on the right by $Z$ now
gives $Z=s(U)p(U)Z+t(U)r(U)Z=0$, a contradiction. The order of the
factors allows the ambient algebra to be noncommutative.

The motivating comparison is in Sandeep Varma, *On descent and the generic
packet conjecture*, §4.3, p. 131 (`varma-descent-generic-packet-2017-pdf`,
SHA-256 `e906413801aee07fff242bd82c757bdd4cfa6741a8190dffd219db63d289199a`).
