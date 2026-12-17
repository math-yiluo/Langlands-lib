# Coefficientwise integrality of Cartan lifts

`toralOrbitIntegral` proves `ToralOrbitIntegralStatement` in
`Langlands.Ngo.DeltaCodimension`. This is the valuative deduction described
in [ToralOrbit](ToralOrbit.md). It combines the
[orbit determinant identity](ToralOrbitDeterminantProof.md) `toralOrbitDeterminant`
with the [integrality criterion for tuples](../../Algebra/RootValuation/OrbitIntegralityProof.md)
`Langlands.RootValuation.orbitIntegrality`.

## The determinant after evaluation

Let $y$ be the given ring homomorphism into $K[[u]]$ and write $D$ for
the full root discriminant. Choose the orbit matrix from the determinant
statement, with determinant square $q$ and invariant $s$ satisfying
$qs=D^n$. Let $a$ be the determinant of the matrix after applying $y$.
Since a ring homomorphism preserves determinants, $a^2=y(q)$ and
$a^2 y(s)=y(D)^n$.

For a series $f$, let $L(f)$ be the constant term after removing the
initial power of $u$, with $L(0)=0$. Mathlib's `PowerSeries.divXPowOrder_mul`
shows that $L$ is multiplicative. Thus

$$
 L(a)^2 L(y(s)) = L(y(D))^n \in R^\times.
$$

Both factors on the left lie in $R$ by the invariant coefficient hypothesis,
so $L(a)^2$ and its inverse lie in $R$. If $x\ne 0$ and $x^2\in R$,
then $x\in R$ since otherwise $x^{-1}\in R$ and $x=x^2x^{-1}$.
Applying this to $L(a)$ and its inverse gives `UnitLeadingTerm` for $a$
at its own order. This argument uses no integrality of the higher
coefficients of $a$.

## The subring of tuples

Write $A$ for the toral algebra and $W$ for the Weyl group. Use a polynomial
ring over $A$ with a variable $Z_t$ for every $t\in R[[u]]$. Each polynomial
involves only finitely many of them. For $g\in W$, let $g p$ mean the
polynomial obtained by applying $g$ to the coefficients of $p$. Let $E$
evaluate coefficients by $y$ and send $Z_t$ to the image of $t$ in $K[[u]]$.
Take the image of the ring homomorphism

$$
 p \longmapsto (E(g p))_{g\in W}.
$$

The variables give all diagonal integral series, including the constants
from $R$ and the parameter. Constant polynomials give the orbit tuples,
in particular the rows of the evaluated matrix.

Before evaluation, the elementary symmetric polynomial

$$
 Q_r=\sum_{S\subseteq W,\ |S|=r}\prod_{g\in S}g p
$$

has invariant coefficients. Indeed, left multiplication by $w\in W$
permutes the subsets of size $r$ and hence fixes $Q_r$. The hypothesis on
$y$ puts the value of each coefficient in the image of $R[[u]]$. The
finite monomial expansion therefore puts $E(Q_r)$ in the same subring.
This proves `IntegralSymmetricValues` for the entire image. The tuple
criterion now gives integrality in every component. Its identity component
for the constant polynomial $f\in A$ is $y(f)$.
