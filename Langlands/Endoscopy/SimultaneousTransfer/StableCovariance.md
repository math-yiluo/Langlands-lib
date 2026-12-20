# Central translation of stable auxiliary orbital integrals

`stableCovariance` proves [StableCovarianceStatement](Stable.md) for the
[auxiliary extension](Auxiliary.md) $C\xrightarrow{i}J\xrightarrow{\pi}H$
over a characteristic zero nonarchimedean local field $F$. Assume absolute
convergence and coherence of the neutral centralizer measures as in
`Stable.Converges` and `Stable.Coherent`. Let $p,q$ be regular lifts and
$c\in C(F)$ with $q$ geometrically conjugate to $i(c)p$. For arbitrary
transversals $R,T$ of the rational classes in the geometric classes of
$p,q$, respectively, the equality of linear forms is

$$
  \sum_{t\in T} I(t,-) = \chi(c)^{-1}\sum_{r\in R} I(r,-).
$$

In particular, $c=1$ gives independence of both the base point in the
stable class and the representatives used in its sum. The argument derives
this identity from the geometric description of stable conjugacy and the
auxiliary test and orbital integral formulas in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.2.1, pp. 27–28
and I.2.4, p. 34 (`moeglin-waldspurger-2016-twisted-stabilization-1`,
PDF SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

## The projected discriminant

Write $d^x=x^{-1}d\theta(x)$ downstairs and
$A_d=\operatorname{Int}(d)\circ\theta$. Expanding the product in $d^x$
gives the group scheme identity `adjointAt_conj`

$$
  \operatorname{Int}(x)\circ A_{d^x} = A_d\circ\operatorname{Int}(x).
$$

On the Lie algebra, postcomposition on the kernels of reduction over the
dual numbers gives the corresponding linear intertwiner. For any linear
equivalence $e$ satisfying $ea=be$, we have $e(1-a)=(1-b)e$. Thus $e$
carries $\ker(1-a)$ onto $\ker(1-b)$. On the quotients it conjugates the
induced maps of $1-a$ and $1-b$, as one checks on the class of each
vector. `movingDet_congr` applies `LinearMap.det_conj` there.
`sqrtDiscriminant_conj` then applies the same normalized absolute value
and square root on both sides, giving equality of the
[discriminant factors](AlgebraicOrbit.md) at $d^x$ and $d$.

## Pairing the rational classes

Put $z=i(c)$. For $y\in J(F)$ write $r^y=y^{-1}r\varphi(y)$. Centrality
gives $(zr)^y=zr^y$. This formula also holds over $\overline F$.
Indeed `geometricConjugate.translate` pulls the central section back to
$\operatorname{Spec}\overline F$ and uses the multiplicative equivalence
between sections of the base change and points over that test scheme.
Consequently translation by $z$ preserves geometric conjugacy.

`StableRepresentatives.sum_translate` chooses, for each $t\in T$, a point
$r(t)\in R$ and $y_t\in J(F)$ with $t=z r(t)^{y_t}$. Such a choice
exists since $z^{-1}t$ is geometrically conjugate to $p$ and $R$ covers
all rational points in this class. If $r(t)=r(u)$, then
$t^{y_t^{-1}y_u}=u$, so uniqueness in $T$ gives $t=u$. Conversely, for
$a\in R$, coverage by $T$ gives $t^v=za$ for some $t\in T$, $v\in J(F)$.
Cancelling $z$ gives $r(t)^{y_t v}=a$, so uniqueness in $R$ gives
$r(t)=a$. This bijection reindexes the sum by `Finset.sum_bij`.

## Comparing individual terms

For a matched pair write $t=z r^x$ using the lifted right action of
$x=\pi(y_t)\in H(F)$. The projection kills $z$ and intertwines the
actions, so $\pi(t)=\pi(r)^x$. The discriminant factors therefore agree.
Write $K_r,K_t$ for the rational points of the chosen neutral centralizers
downstairs. Coherence transports their Haar measures by
$a\mapsto x^{-1}ax$. The [quotient measure theorem](../../Analysis/Local/QuotientConjugateProof.md)
then gives the measure-preserving homeomorphism

$$
  K_r\backslash H(F)\longrightarrow K_t\backslash H(F),\qquad
  K_r b\longmapsto K_t x^{-1}b.
$$

By surjectivity of $\pi$ on points, the lifted action commutes with
translation by $z$ as well. The pullback of the integrand at $t$ is

$$
  f(t^{x^{-1}b})=f(zr^b)=\chi(c)^{-1} f(r^b).
$$

`Stable.normalized_translate` changes variables, takes the scalar outside
the integral, and uses the discriminant equality. This proves the identity
of individual normalized forms. Applying it in the reindexed sum and
factoring out the common scalar gives the asserted covariance.
