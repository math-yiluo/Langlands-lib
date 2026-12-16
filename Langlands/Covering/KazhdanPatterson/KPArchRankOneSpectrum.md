# Spectral coordinates for a complex column

This module derives the domain and inverse properties of `columnSquares`
from `KPArchPowerJacobian`. Its origin is the elementary identity that
adjoining a column $z$ to a matrix adds $zz^*$ to the product of the matrix
with its adjoint. In an eigenbasis of the original product this gives
`gramUpdate d z`, the Hermitian matrix $A=\operatorname{diag}(d)+zz^*$.
Here $d$ is real, and `orderedSpectrum` puts the eigenvalues in increasing
order with multiplicity.

## Diagonal evaluation and simplicity

For $z_i\ne 0$, `gramUpdate_eval` gives

$$\det(d_i I-A)=-|z_i|^2\prod_{l\ne i}(d_i-d_l).$$

At row $i$ only the term $-z_i z^*$ remains. Subtracting multiples of
that row removes the outer product from all other rows. The result is
a diagonal matrix times the identity with one row replaced. Linearity in
that row gives the displayed formula. In particular, for distinct $d_i$
and all $z_i\ne 0$, no eigenvalue is any $d_i$.

`gramUpdate_injective` proves simplicity under these hypotheses. Each
vector $v$ of the orthonormal eigenbasis, with eigenvalue $u$, has components
$v_i=(z^*v)z_i/(u-d_i)$. Applying the adjoint eigenvector matrix shows that
$z^*v$ cannot vanish, and that two vectors with the same $u$ would give
proportional distinct coordinate vectors. This rules out repetition.

## A positive coordinate domain

Take $d=(0,x)$ for distinct positive $x_1,\ldots,x_k$. The zero coordinate
represents the extra row in the triangular construction. For $P>0$ the
set `columnDomain x P` consists of free parameters $y$ for which the
completed tuple $u=\texttt{withProduct}\ P\ y$ is positive and strictly
increasing, and all entries of $t=\texttt{columnSquares}\ x\ P\ y$ are
positive.

For $z=(a,v)$ with every entry nonzero and $P=|a|^2\prod_i x_i$,
`gramUpdate_coordinates` constructs $y$ in that domain with $u$ the
ordered spectrum of $A$ and $t_i=|v_i|^2$. Positive semidefiniteness and
exclusion of zero imply positivity. Evaluation at zero gives the product,
and the evaluations at $x_i$ give the squared moduli.

`columnSquares_bijOn` proves that $y\mapsto t$ is a bijection onto the
positive orthant. For injectivity, two spectra giving the same $t$ yield
monic polynomials of degree $k+1$ agreeing at $0,x_1,\ldots,x_k$. Polynomial
interpolation gives equality, and sorting the roots recovers $u$ uniquely.
For surjectivity choose the entries of $z$ to be the positive square roots
of $P/\prod_i x_i$ and the prescribed $t_i$. Finally,
`gramUpdate_orderedSpectrum` identifies the spectrum whenever these data are
realized, independently of the phases of the column.
