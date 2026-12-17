# Twisted norm pullback and comparison of constants

`Langlands.Endoscopy.Weighted.LogGerm.twistPullback` proves
[`TwistPullbackStatement`](TwistPullback.md). This is the split-coordinate
calculation in C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1 (2016), II.4.7(5)–(6), pp. 308–309, with the
constant comparison used in II.4.8, p. 309. The source is
`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.

Let $F$ be a characteristic-zero nonarchimedean local field with
residue-normalized absolute value $|\cdot|_F$. The integral matrix $D$ gives
$\xi(a)_j=\prod_i a_i^{D_{ji}}$. Each coordinate is continuous as a finite
product of integral powers in $F^\times$, so $\xi$ is continuous.

## Choosing roots and preserving independence

Under `TwistRoots`, the restrictions of the roots along each twist orbit
coincide. For every $\alpha\in S'$, `TwistRoots.power` gives $b_\alpha\in S$
and a positive exponent $m_\alpha$ with
\[
 D^t\alpha=m_\alpha b_\alpha,\qquad
 \alpha(\xi(a))=b_\alpha(a)^{m_\alpha}.
\]
The norm gives the orbit length $n_\beta$, and the doubled norm gives
$2n_\beta$. Both exponents are prime to the residue characteristic $p$,
since $p\nmid n_\beta$ and $p>5$. The proof uses
`CharZeroLocalField.valuation_natCast_eq_one` and `Valuation.mem_unitGroup_iff`
to put the image of $m_\alpha$ in the integral unit group. Hence
`residueNormalizedAbsoluteValue_unit` gives $|m_\alpha|_F=1$.
The choices extend to functions on all characters by allowing the pair
$(0,1)$ outside $S'$.

For any permitted family $(\alpha_k)$ in $S'$, injectivity of `pullReal D`
preserves linear independence over $\mathbb R$. Casting the integral equality
above coordinatewise identifies the image family with
$(m_{\alpha_k} b_{\alpha_k})_k$. Each multiplier is a real unit, so
`LinearIndependent.units_smul_iff` removes the factors and proves
independence of $(b_{\alpha_k})_k$. This supplies `RootPullback`.

## Radii, domains and general position

The radius $d(a)=\sum_i|a_i-1|_F$ is nonnegative. Each summand tends to
zero at one by `rankOneRadius_spec` applied to the corresponding projection.
Taking the finite sum proves `IsRadius`, both for $d$ and for its analogue
$d'$ on the target.

For $0\le r<1$, the condition $|x-1|_F\le r$ defines a subgroup of
$F^\times$. Indeed, the ultrametric inequality gives $|x|_F=1$ on this ball.
Closure under multiplication and inversion then follows from
\[
 xy-1=x(y-1)+(x-1),\qquad x^{-1}-1=-x^{-1}(x-1).
\]
Near one, take $r=d(a)<1$. Every $a_i$ belongs to this subgroup, hence so
does every integral character evaluated at $a$, including each row of $D$.
Thus
\[
 d'(\xi(a))\le |J|d(a)\le Kd(a),\qquad K=1+|J|.
\]
This choice keeps $K$ positive even for empty $J$.

Since each $b_\alpha(a)$ tends to one, the second identity of
[`unitPowerNorm`](../UnitPowerNormProof.md) gives
\[
 |\alpha(\xi(a))-1|_F=|b_\alpha(a)-1|_F
\]
on a common neighborhood for all $\alpha\in S'$ by finiteness. In particular,
a target root taking value one forces the corresponding source root to take
value one. This proves preservation of general position near one. For any
source domain parameter $t>0$, points in that domain sufficiently near one
satisfy
\[
 (t/K)d'(\xi(a))\le t d(a)<|b_\alpha(a)-1|_F=|\alpha(\xi(a))-1|_F.
\]
The target parameter $t/K$ therefore gives the domain inclusion in `Controls`.

## Transporting an expansion and extracting its constant

Write $v$ for an expansion representative of $f$ with constant $c$ and
error exponent $s>0$. The logarithmic pullback part of
[`logGermTransfer`](../LogGermTransferProof.md) gives $v\circ\xi$ the same
constant. It uses the symmetric unit-power identity for the logarithmic
factors and the independence proved above. The error pullback part applies
to $f-v$ with the two radii and `Controls`. A target bound with constant
$C$ for parameter $t/K$ yields a source bound $CK^s d(a)^s$ for parameter
$t$. This proves the expansion of $f\circ\xi$ with constant $c$.

If $g$ has a source expansion with constant $e$ and agrees with $f\circ\xi$
in general position near one, the constant extraction part of
`logGermTransfer` compares the two expansions. `UniqueModuloError` makes
the representatives agree in general position, and `SeparatesConstants`
then gives $c=e$. These two assumptions on the source enter only in this
last comparison. The root data, expansions and generic equality used in
the geometric application remain hypotheses.
