# Unipotent coordinates for a split orbital integral

The homeomorphism `nHomeo` identifies $F$ with $N$ by $u\mapsto n(u)$ and has
inverse given by the upper right entry. It sends addition to multiplication.
The measure `du` is the image of the [self-dual measure](SplitMatrixFourier.md)
$\lambda$ under this map. Translation invariance follows by transport, and the
image of the ring of integers is compact open with finite positive mass, proving
that `du` is Haar.

The orbital convention evaluates $\phi$ at $g^{-1}\cdot x$. In the
[quotient formula](SplitMatrixCell.md) this becomes
$\phi(k^{-1}\cdot(n(u)^{-1}\cdot x))$. `orbitalIntegral_eq_nk` rewrites the
orbital integral as `iwasawaConst ψ dt` times the integral of this function for
$\lambda\otimes dg|_K$. The constant is the reciprocal of the product of the
$T\cap K$ and $N\cap K$ masses. For $x=\operatorname{diag}(p,s)$ the matrix
$n(u)^{-1} x n(u)$ has diagonal $(p,s)$ and upper right entry $(p-s)u$.

`integrable_conj` justifies subsequent uses of Fubini. For a continuous family
$c(y)$ with continuous left inverse $\pi$, a nonzero value of
$\phi(k^{-1}\cdot c(y))$ with $k\in K$ forces
$y\in\pi(K\cdot\operatorname{tsupport}\phi)$. This set is compact by joint
continuity of the adjoint action. The integral thus reduces to a continuous
function on the product of two compact sets for measures finite on compact sets.
