# Normalizing the two spherical shifts

Let $F$ be a number field and $v$ a finite place of residue cardinality $q$.
Write $x,y$ for the shifts of `splitPlaceShifts v` at $\{0\},\{1\}$,
respectively. On the determinant norm-one diagonal group write $d(z)$ for
`diagonalDegree F z`, the logarithm of the norm of the first idèle.

The two log norms add to zero by the determinant constraint. Hence $2d$
is their difference, in which the common central multiplier from normalization
cancels. The local inverse uniformizer gives
$d(x)=-\log |\varpi|_v/2>0$ and $d(y)=-d(x)$. In particular the determinant
shift $xy$ and its inverse have degree zero, and $\exp d(x)=\sqrt q$ by the
normalized absolute value formula.

`splitNormalize F` is the complex linear map $Nf(z)=e^{d(z)}f(z)$ on compactly
supported continuous diagonal tests. The product formula makes $Nf=f$ at
rational diagonal elements. Whenever $g(z)=q f(zx)+f(zy)$, additivity of
$d$ and the exponential formula give

$$q^{-1/2}Ng(z)=Nf(zx)+Nf(zy).$$

Likewise, if $g(z)=f(zt)$ for either determinant shift $t$, then
$Ng(z)=Nf(zt)$. These pointwise implications apply to Abel transforms
satisfying the spherical recurrences.
