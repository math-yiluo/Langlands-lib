# The full torus of a regular signed norm

Let $E/F$ be a finite extension in characteristic zero and let $\sigma$
be an involutive $F$-automorphism of $E$, possibly the identity. Write
$\theta$ for the signed general linear twist attached to $\sigma$.
For $y\in\mathrm{GL}_n(E)$ let $A$ be `signedTangentAction` and set
$N=y\theta(y)$. Then $A^2$ acts by conjugation by $N$ on the matrix
algebra. If $N$ has separable characteristic polynomial, then

$$\dim_F\ker(1-A^2)=n[E:F].$$

This internal calculation identifies the full torus dimension in the
comparison of discriminants. The signed adjoint reverses multiplication
and takes a group element to the inverse of its twist. Squaring the action
therefore identifies the kernel with the commutant of the norm. The cyclic
basis theorem `Langlands.BaseChange.regularCyclicBasis` explains its
size by evaluation on a cyclic vector. No exponential chart is needed.
