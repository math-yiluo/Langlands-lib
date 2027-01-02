# Good reduction and the outside levels of the projective involution

`Langlands.Stabilization.Descent.pgl2Levels` proves the four assertions of
[`PGL2LevelsStatement`](PGL2Levels.md). The arithmetic uses the matrix
`M` of [`PGL2Involution`](PGL2Involution.md) and the valuation and level
predicates of [`ParameterPlaces`](ParameterPlaces.md).

## Enlarging the set of places

Let $T$ be the union of the finite places in `bad` and the inverse images
under `primeOf` of all primes up to $\max(5,N+1)$. This second list is
finite because the underlying natural number determines the prime. Take
$V$ to be the disjoint sum of all infinite places and $T$, and take
$S=\mathtt{primeOf}(T)$. Injectivity of `Rat.HeightOneSpectrum.primesEquiv`
gives the equivalence required by `Covers` for each finite place. Its inverse
supplies a place in $T$ for every prime within the bound.

The matrices
\[
 M=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
 M^{-1}=\begin{pmatrix}0&1\\-1&0\end{pmatrix}
\]
pass both halves of `integralAt` at every prime. The proof enumerates the
four entries of each matrix and simplifies their norms.

## Units and inertia at an odd prime

Fix a finite place $v$ with $p=\mathtt{primeOf}(v)\ne 2$. If $2$ belonged
to the corresponding prime ideal, its image under the identification of
$\mathcal O_{\mathbb Q}$ with $\mathbb Z$ would give $p\mid 2$ by
`Rat.HeightOneSpectrum.natGenerator_dvd_iff`. This contradicts primality
and $p\ne 2$. Thus the multiplicative valuation of $2$ is one, and
`valuedAdicCompletion_eq_valuation` gives the same equality on the completion.
The relation `FiniteCompletion.valuativeRel v` comes from this valuation.
Equivalence of valuations preserves the unit test, so the extension to the
algebraic closure gives `LocalUnit v 2`.

Write $w$ for `LocalGalois.localClosureValuation` and take $i^2=-1$.
Every Galois image of $i$ has the same square, hence is $i$ or $-i$.
Since $w(i)^2=1$ and $w(i)$ is nonnegative, $w(i)=1$. In particular $i$
is integral. For an inertia element $\sigma$, `LocalGalois.absoluteInertia_mem`
gives equality of the residues of $\sigma(i)$ and $i$. Their difference
belongs to the maximal ideal, so $w(\sigma(i)-i)<1$. The negative image
would give $w(-2i)=w(2)w(i)=1$. This proves that inertia fixes each root.

## Root values and the chosen level

For `EigenRatio`, the relations $a+c=0$ and $ac=1$ imply $c\ne0$ and
$z=a/c=-1$. The value $z$ is a unit, and $z-1=-2$ is a unit by the same
calculation for $2$. The additional test for $z+1$ applies only when
$z\ne-1$, so `GoodRoot` holds for either choice of the sign condition.

If `Covers V S` and $2\in S$, every finite place outside $V$ is odd.
The first clause of `StandardOutside` identifies all its root values as
such ratios, proving `Outside.Good`. For the second half of `GoodLevel`,
use the supplied point $a$ whose value is $j(\epsilon)$. As $\epsilon$ is
the projective image of $M$, integrality of $M$ puts $a$ in the chosen
level by the compatibility of $j$. The supplied equality for `chi`
identifies its class with the restricted parameter. Only this last
assertion about `GoodLevel` uses the standard coordinates.
