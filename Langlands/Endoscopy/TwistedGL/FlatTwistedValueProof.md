# The twisted operator is constant in the compact model: proof

The module `FlatTwistedValueProof` proves `FlatTwistedValueStatement`
(AGIKMS, pp. 70–71, the compact model continuation of the upper arrow of
Theorem 3.4.2) as `flatTwistedValue`. The argument is the theorem
`flatTwistedValue_of_equalInversionShift`, which derives the statement from
`EqualInversionShiftStatement`, applied to `equalInversionShift` from the
module `EqualInversionShiftProof`.

Notation. $E_{a\to b}$ is `extendParameterEquiv π a b`, the identification of
$I(\pi,a)$ with $I(\pi,b)$ that keeps the restriction of a section to
$\mathrm{GL}_n(\mathcal O_F)$. $\theta a$ is `thetaParameter a`, so
$\theta a(i) = -a(\bar i)$ with $\bar i$ the reversed index, and $\delta$ is
`thetaBlocks F c hc hcont D π`, the pinned twist of the blocks in reversed
order.

## Compact transport

All of the following are proved by injectivity of compact restriction
(`compactRestriction_injective`).

- `extendParameterEquiv_comp_apply`, `extendParameterEquiv_self_apply` and
  `extendParameterEquiv_symm_apply`: $E_{b\to d}E_{a\to b} = E_{a\to d}$,
  $E_{a\to a} = \mathrm{id}$ and $E_{a\to b}^{-1} = E_{b\to a}$.
- `induceBlocks_extendParameterEquiv`: the induced block maps commute with
  $E_{a\to b}$, because on $\mathrm{GL}_n(\mathcal O_F)$ they act on section
  values only (`compactRestriction_inducedBlockMap`).
- `inducedCast_extendParameterEquiv`: casts along equalities of shape,
  blocks and parameters commute with compact transport
  (`compactRestriction_inducedCast`).
- `PinnedPullback.extendParameterEquiv_apply`: for pinned pullbacks $P$ at
  $a$ and $Q$ at $b$, $Q\,E_{a\to b} = E_{\theta a\to\theta b}\,P$. At
  $k\in\mathrm{GL}_n(\mathcal O_F)$ both sides are the reindexed value of the
  section at the pinned twist of $k$ (`PinnedPullback.eval`). The pinned twist
  preserves $\mathrm{GL}_n(\mathcal O_F)$ (`glTwist_mem_maximalCompact`), so
  that value does not change under compact transport.
- `normalizedValue_extendParameterEquiv`: assume
  `EqualInversionShiftStatement`. Let $x$ and $y$ both be equal across every
  inverted pair of $\sigma$, and let $N_x$, $N_y$ be normalized values at $x$
  and $y$. Then $N_y E_{x\to y} = E_{\sigma x\to\sigma y} N_x$. Both values
  agree with the same normalized value at zero up to compact transport.

## The sorted parameter

`thetaParameter_smul_eq_of_inversion`. Suppose $s$ is real with weakly
decreasing real part and $\theta s(w^{-1}k) = s(k)$ for all $k$. Let $(i,j)$
be an inversion of $w$, so $i<j$ and $w(j)<w(i)$. Then
$\theta s(i) = s(w(i))$ and $\theta s(j) = s(w(j))$, so monotonicity gives
$\operatorname{Re}\theta s(i)\le\operatorname{Re}\theta s(j)$. Since
$\bar j<\bar i$, it also gives
$\operatorname{Re}\theta s(i)\ge\operatorname{Re}\theta s(j)$. The imaginary
parts vanish, so $\theta s(i) = \theta s(j)$. As $\theta(zs) = z\,\theta s$,
the same equality holds for every complex multiple $zs$.

## Transport of a twisted value

`IsTwistedValue.extendParameter`. Assume `EqualInversionShiftStatement`. Let
$U$ be a twisted value at $s$ whose factors are a pinned pullback $P$, a
normalized value $N$ at $\theta s$ followed by a cast, and the induced block
equivalences. Suppose $\theta s$ and $\theta t$ are equal across the
inversions of $w$, and the permuted $\theta t$ equals $t$. Then
$E_{s\to t}\,U\,E_{t\to s}$ is a twisted value at $t$. Its factors are:

- the pinned pullback `pinnedChoice` at $t$;
- a normalized value $N_t$ at $\theta t$, followed by the cast along the same
  equalities of shape and blocks. $N_t$ exists by
  `EqualInversionShiftStatement`. The blocks $\delta$ are irreducible,
  admissible and tempered by the first conclusion of `topBijection`;
- the same block equivalences.

The identity of sections follows by moving $E$ through each factor with the
lemmas above.

`IsTwistedValue.covariant`. Every twisted value $V$ at $t$ satisfies
$V(I(g)f) = I(\mathrm{glTwist}\,g)(Vf)$. The pinned pullback is an
equivalence from $I\circ\mathrm{glTwist}$, and the pinned twist is an
involution (`glTwist_glTwist`). The remaining two factors are intertwining
maps (`pinnedComposite_covariant`).

## The theorem

Put $W = E_{s\to 0}\,U\,E_{0\to s}$. By `flatOperator_conj_apply`,
`flatOperator W t` is $E_{s\to t}\,U\,E_{t\to s}$ for every $t$.

- At $t=s$ this is $U$.
- At $t=0$ it is $W$, and `IsTwistedValue.extendParameter` shows that $W$ is
  a twisted value. Here $\theta 0 = 0$.
- At $t = zs$, apply `IsTwistedValue.extendParameter` again. The inversion
  condition comes from `thetaParameter_smul_eq_of_inversion`. The permuted
  parameter is $\theta(zs)(w^{-1}k) = z\,\theta s(w^{-1}k) = z\,s(k)$.
  Covariance then follows from `IsTwistedValue.covariant`.

The hypothesis $\theta s(w^{-1}k) = s(k)$ is read off from the cast in the
given twisted value $U$.
