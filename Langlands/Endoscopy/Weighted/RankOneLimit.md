# A rank one correction from the first nonzero polynomial coefficient

Arthur, *The local behaviour of weighted orbital integrals*, §3,
pp. 237–240, defines a root correction by the largest Laurent pole in
an extremal vector and uses it in Lemma 3.1 for adjacent parabolics.
`RankOne.RankOneLimitStatement` states an analytic version for the
symmetric root difference used in Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, II.1.5, pp. 194–196. It gives
conditions for an almost everywhere limit on the product of the Levi
orbit and the radical. It assumes a polynomial formula in radical
coordinates and a common pole order on almost every Levi fiber. It does
not establish those geometric inputs or prove the implications below.

## Choice of exponent

Write $t=χ(b)$ and $T=t-1$. For a vector $P$ of polynomials in $T$
with polynomial coefficients in the radical variable $z$, `Order P N d`
means that $0≤d≤N$ and the least exponent with a nonzero coefficient
in any component is $N-d$. The coefficient need only be nonzero as a
polynomial. `OrderStatement` asserts existence and uniqueness of $d$
if some coefficient of degree at most $N$ in $T$ is nonzero. This is
the minimum exponent calculation for a denominator of order $N$.

## Vector limit

Suppose $t$ tends to one avoiding one and $u(b)$ tends to $c≠0$. In
characteristic zero, `VectorLimitStatement` gives at each fixed $z$

$$
 T^N u(b) v(b)=P(T,z) \quad\Longrightarrow\quad
 (t-t^{-1})^d v(b)\longrightarrow
 \frac{2^d}{c}\,[T^{N-d}]P(T,z).
$$

The identity on the left need hold only eventually. Indeed, remove
$T^{N-d}$ from the polynomial, then use
$t-t^{-1}=T(1+t^{-1})$ eventually. The factor $2^d$ matters even at
residue characteristic two. The limit may vanish at special $z$.

## Almost everywhere positivity

`PolynomialRatio` allows the coefficients and the radical coordinate
map $z_x$ to vary with the Levi coordinate $x$. For almost every $x$,
the radical measure maps to a measure absolutely continuous with
respect to a finite product of a sigma-finite measure vanishing on
singletons. The event that the leading vector evaluated at $z_x(y)$
is nonzero must be jointly measurable. For each such $x$, one nonzero
component polynomial suffices to apply `Langlands.Analysis.ae_eval_ne_zero`.
The leading vector is therefore nonzero almost everywhere in the
product by Fubini.

The vector formula and the identification of $h_b(x,y)$ with the norm
of the corrected vector raised to a real power $s$ are required eventually
at almost every pair. `RatioLimitStatement` gives a positive finite limit
there, since real powers are continuous at a strictly positive argument.
This covers any sign of the weight pairing, including zero. The result
provides the limit in `ParabolicMotion.factor` once the ratio has been
identified with its chart expression.
