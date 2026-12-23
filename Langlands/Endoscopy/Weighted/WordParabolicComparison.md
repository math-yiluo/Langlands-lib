# Parabolic conjugacy from a common upper additive curve

`Langlands.Endoscopy.Weighted.GradedNilpotent.wordParabolicComparison` proves
`WordParabolicComparisonStatement` from [AssociatedExponential](AssociatedExponential.md).
Let $K$ be algebraically closed and $H$ an affine connected reductive group
over $K$. Suppose that the cocharacters $\phi,\psi$ satisfy
`IsWeylWordCocharacter` for $(f,g)$ and $(f,g')$, respectively. We construct
$h\in P(\phi)(K)$ with $\psi=\operatorname{Int}(h)\circ\phi$. The proof uses
the word identities and polynomial curves directly. It needs neither a rank
bound nor a restriction on the characteristic. Connected reductivity is
retained in the statement and plays no role in the argument.

## Cancelling the common upper curve

Write $w_g(t)=f(t)g(-t^{-1})f(t)$ for $t\in K^\times$. The word formula
$w_g(t)=\phi(t)w_g(1)$ and inversion of $\phi$ by $w_g(1)$ give
$w_g(bt)\phi(t)=w_g(b)$ (`word_shift`). For $s\ne 0$ set $b=-s^{-1}$.
Moving $f(b/t)$ past $\phi(t)$ by the scaling identity gives `word_identity`,

$$
g(s/t)\phi(t)f(b/t)
 =g(s/t)f(bt)\phi(t)
 =f(-bt)w_g(bt)\phi(t)
 =f(-bt)w_g(b).
$$

Multiply this identity on the right by the inverse of the identity for
$g',\psi$. The two factors $f(b/t)$ cancel, so `quotient_identity` gives

$$
g(s/t)\phi(t)\psi(t)^{-1}g'(s/t)^{-1}
 = f(-bt)w_g(b)\bigl(f(-bt)w_{g'}(b)\bigr)^{-1}.
$$

For each fixed nonzero $s$ the right side comes from a point over $K[T]$.
Indeed, substitute $-bT$ in the polynomial curve for $f$ and use multiplication
and inversion in $H(K[T])$ with the constant word values.

## Specializing the auxiliary parameter

In `quotient_extension` the left side is realized by a single point over
$K[S][T,T^{-1}]$. Substitute $ST^{-1}$ in the polynomial points for $g,g'$
and evaluate both cocharacters at the universal unit $T$. This construction
makes sense even at $S=0$.

The lemma `polynomial_specialization` applies `Lie.pointCoordinates` to
such a point. Equality of Laurent polynomials can be checked at all nonzero
field elements by clearing a power of $T$ and using infinitude of $K$.
Thus for every nonzero $s$ the specialized Laurent point equals the image
of the polynomial point constructed above. For every coordinate and every
$n<0$, the coefficient of $T^n$ lies in $K[S]$ and vanishes at all these $s$.
It is identically zero. In particular the specialized coordinate map at
$S=0$ lands in $K[T]$. The ring map `GradedFormallySmooth.polynomialLift`
together with injectivity of the polynomial inclusion gives a $K$-algebra
map into $K[T]$, hence a point $q\in H(K[T])$. Since additivity implies
$g(0)=g'(0)=1$, we have $q(t)=\phi(t)\psi(t)^{-1}$ for $t\ne 0$.

## The limit and the parabolic

Set $d=q(0)$. For each unit $a$, the polynomial points $q(aT)$ and
$\phi(a)q(T)\psi(a)^{-1}$ agree on all nonzero $t$ by multiplicativity.
They agree over $K[T]$, so evaluation at zero gives
$d=\phi(a)d\psi(a)^{-1}$. Thus `limit_conjugates` yields
$\psi(a)=d^{-1}\phi(a)d$.

For $h=d^{-1}$ the orbit satisfies
$\phi(t)h\phi(t)^{-1}=q(t)h$. In `mem_parabolic_of_polynomial` equality on
units gives equality over $K[T,T^{-1}]$. The lemma `orbit_extension` uses the
polynomial and Laurent spectrum comparisons in `GmCoordinateAction` and
`AffineLine.whiskerLeft_comp_of_laurentInclusion` to turn this polynomial
formula into an extension of `Dynamic.orbit`. This proves membership in
`Dynamic.parabolic φ`.

Finally, transport $h$ from the coefficient test for $K$ to the identity
test on $\operatorname{Spec} K$. The formula `comp_innerIso_hom` identifies
its conjugation action. Since $H$ is separated and $K$ is algebraically
closed, `Gm.hom_ext_kpoints` upgrades the equality on points to the asserted
equality of cocharacters.
