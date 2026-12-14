# Diagonal translation of a Whittaker coefficient

`kpPrincipalDiagonalBound` proves `KPPrincipalDiagonalBoundStatement`. Let $O$
be a local domain in a field $F$, and let $\Phi$ be an additive character for
which the annihilator of $O$ is $O$. Put $d=r+1$ and write $K(s)$ for the
principal subgroup of $\mathrm{GL}_d(O)$ at a nonunit $s$. Take a group $E$
with a projection homomorphism to $\mathrm{GL}_d(F)$, a lift $b$ of the
diagonal with entries $u^i$ for $0\le i<d$ and $0\ne u\in O$, and a
homomorphic lift $\sigma$ of $K(s)$. Assume that whenever conjugation by $b$
carries one lifted element to the projection of another downstairs, the same
conjugation identity holds upstairs. Let $U\subseteq E$ contain the lifted
upper unitriangular part of $K(s)$ and satisfy $bUb^{-1}\subseteq U$.

Suppose a complex representation $\rho$ has finite orbits under $\sigma(K(s))$
and a vector $v$ fixed by this subgroup with $\ell(v)\ne0$ for a linear form
$\ell$. Assume on $U$ that $\ell$ transforms by $\Phi$ applied to the first
superdiagonal sum of the projected matrix. For $t=u^m$ divisible by $s$,
the space fixed by $\sigma(K(t^2))$ has dimension at least
$|(s)/(t)|^{d(d-1)}$ whenever this space is finite dimensional and the image
ideal is finite.

The argument derives the hypotheses of `KPPrincipalWhittakerBound`.
Put $a=b^{2m}$. Conjugating a lower triangular element of $K(s)$ by the
projection of $b$ multiplies entry $(i,j)$ for $i\ge j$ by $u^{i-j}$.
The resulting matrix lies in $K(s)$ by the local ring unit criterion.
Iteration upstairs shows that $\rho(a^{-1})v$ is fixed by the lower triangular
part of $K(t)$. Conjugation by $a$ on the lifted upper unitriangular part
stays in $U$ and divides each projected first superdiagonal entry by $t^2$.
Thus $\ell\circ\rho(a)$ transforms by the character constructed in
`KPPrincipalAdditiveCharacter`, and its value on the translated vector is
$\ell(v)$. The Whittaker averaging bound applies.
