# Intertwining the integrated twisted action on a common fixed space

`standardActionReduction` proves `StandardActionReductionStatement`. It assumes
`TwistedRadicalQuotientStatement` and derives `StandardActionStatement`.
Write $P,Q$ for the two charts, $N$ for the level, $i,j$ for the inclusions of
the full fixed spaces $H,K$, and $J$ for the continuing fraction. The integral
and twisted action conventions are those of `StandardIntertwining` and
`TwistedInduction`, motivated by Waldspurger, *La formule des traces locale
tordue*, arXiv:1205.1100v2, §1.9, p. 21, and §2.5 (3), p. 37.

## One finite sum for both actions

Fix a regular parameter $s$ in the specified set and a test function $f$.
Suppose its integrated actions at $s$ are $iT$ and $jT'$. These factorizations
are only given at $s$. For all unitary parameters $t$, `fixed_iff` identifies
$\operatorname{im} i$ with the $N$-fixed vectors of the realized group action
at $t$. On the compact subgroup, right translation by $N$ is independent of
$t$ by `SameRestriction`. Factorization into Levi, radical and compact parts
then gives the assertion everywhere. The same argument applies to $j$.
The level is compact since it is closed in the common compact subgroup.
Replace $f$ by its left convolution with the normalized indicator of $N$.
By `average_apply` this projects the output onto the fixed space, and the
factorizations show that it leaves both actions unchanged at $s$.

For a twisted point $d$ take the two translated sections as functions of all
unitary parameters and all vectors of the corresponding fixed spaces. The
pair is locally constant in $d$. Indeed, near $d$ one may write a point as
$d\alpha(b)$ with $b\in N$ and $\omega(b)=1$, using local constancy of the
character. Twisted covariance and fixedness give equality simultaneously for
all parameters and vectors. Multiplying by the averaged test function gives
a compactly supported locally constant function in a product of function
spaces. Its algebraic integral belongs to the span of the original pairs.
Writing that element as a finite linear combination and evaluating the two
components proves `common_sum`. In particular the coefficients $c_d$ and the
points $d$ are the same on both sides and independent of $t$.

`polynomial` uses compact polynomiality of twisted induction and the integrated
polynomial formula. Compose each coefficient with the inclusion on the right
and a linear left inverse of the inclusion on the left. The evaluated operator
already has image in the fixed space by averaging. Thus the resulting finite
Laurent sums $p,q$ recover the common translate formulas after inclusion, and
$p(s)=Ti$, $q(s)=T'j$ in unitary notation.

## Evaluation at complex twists

Choose a factorization $x=i_P(b)u k$ at each point, and put
$h(b)=e(\operatorname{height}(b))$. For a section $v$ of twist zero,
`valueAt` is $z(h(b))v(x)$ at a complex character $z$. On unitary characters
this coincides with evaluation of the realized section by covariance and
agreement on the compact subgroup (`eval_at`).

`extend_phase` uses Haar orthogonality to separate the lattice characters on
the real torus. Linear independence of distinct monoid homomorphisms then
gives a linear functional on functions on that torus taking the phase at each
lattice vector $y$ to $z(y)$. Apply it after pairing an identity of finite
sums with an arbitrary algebraic linear functional. Separation by the dual
proves `extend_identity` for vector values. This gives `valueAt_compact` at
$uk$ and `model_at` for each translate formula. In the latter, the exponents
on the left add the height of the evaluation point to the exponents of $p$.
On the right, for $xd=j_P(m)y$ in twisted notation, they add $h(m)$ to the
height of $y$. The resulting summand before multiplication by $c_d$ is

$$
  \omega(y) r_P(m) z(h(m))\,\pi(m) A_\tau\, (iv)_z(y),
$$

where $r_P$ is the chart root, $A_\tau$ the inducing twisted operator and
the subscript denotes `valueAt`.

## Comparison under the weak integral

Take any complex parameter and any operator $D$ satisfying `StandardIntegral`
for the chosen quotient measure. At a target compact point $k$, `decompose`
writes $kd=j_Q(m)u k'$ for each $d$ using the target factorization and twisted
right action. For a target radical element $w$, `move_radical` gives

$$
  wkd=j_P(m)\big((\operatorname{ad}_{U_Q}m)^{-1}(w)u\big)k'.
$$

Here the two twisted embeddings agree. The character on the radical is
trivial, so its contribution in the summand is $\omega(k')$. `integral_at`
takes the representative supplied by the standard integral at $k'$ and
identifies its values using the chosen factorizations. The geometric hypothesis
supplies the measurable equivalence of the left quotient induced by the
parenthesized expression, with pushforward factor $r_Q(m)/r_P(m)$.

`pullback` shows that precomposition with $\pi(m)A_\tau$ preserves smooth
functionals. First translate in the contragredient by $m^{-1}$. Pull an open
fixing subgroup back along the Levi automorphism and intersect with the open
kernel of the inducing character. The intertwining identity of $A_\tau$ gives
fixedness there. Hence `transform` can change variables in each scalar
integral, including its integrability assertion. Multiplying the source
scalar by the measure factor replaces $r_P(m)$ by $r_Q(m)$, so `term` gives
the corresponding target summand evaluated on $j(Dv)$.

Sum these weak integrals with the common coefficients. On quotient
representatives the integrand agrees with the one for $p(z)v$ by `model_at`.
Its representing vector is the target formula `target_at` applied to $Dv$.
Uniqueness of weak integrals, determination by compact restriction and
injectivity of $j$ now give $q(z)D=Dp(z)$ (`integral_commutes`).

## Continuation

Write $J=B/a$ with Laurent numerator and denominator. By `Continues`, on a
neighborhood in the interior of the convergence domain where $a$ is nonzero,
the preceding equality holds for $D=J(z)$. For each $v$ the difference
$q(z)B(z)v-B(z)p(z)v$ therefore vanishes there. It is holomorphic along the
entire curves in `ComplexTwist.eq_zero` by finite sums and evaluation of
continuous linear maps. That identity principle gives vanishing at the
unitary character of $s$. Regularity permits division there. Substitution of
the two compressed actions and the given family's value yields
$(T'j)J(s)=J(s)(Ti)$ as required.
