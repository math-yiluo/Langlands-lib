# The twisted weight under signed root shifts

`Langlands.Endoscopy.Weighted.ChamberWeight.rootWeight` proves
[`RootWeightStatement`](RootWeight.md). Its two parts are `rootHull` and
`signedSegments`. Write $Y_P=-H_P$ for the original positive orthogonal set,
$x_i=\operatorname{pr}_a\alpha_i$ for a restricted root vector and
$V=a\cap(\operatorname{centralSpace} R)^\perp$ for the relative space.

## Wall jumps and the half factor

Let $e_i(P)$ be $x_i$ if $\alpha_i\in P$ and zero otherwise. The one-sided
height `moved` is $G_P=H_P-\sum_i t_i e_i(P)$. For adjacent chambers $P,Q$
with common wall normal $v$ simple in $P$, `endpoint_jump` gives

$$
 e_i(P)-e_i(Q)=d_i v,\qquad d_i\ge 0.
$$

Indeed, a change in membership forces $x_i$ to be parallel to $v$ by
adjacency. If $\alpha_i\in P$, pairing with a point of $P$ gives a positive
coefficient of $v$. If $\alpha_i\in Q$ instead, the same argument in $Q$
gives a positive coefficient of $-v$. Unchanged membership contributes zero.
Consequently, if $Y_P-Y_Q=c v$ then `moved_jump` gives

$$
 (-G_P)-(-G_Q)=\left(c+\sum_i t_i d_i\right)v.
$$

This preserves positivity for $t_i\ge 0$. For arbitrary real $t_i$ the
jump still vanishes under every spectral form annihilating $v$.
By `modified_eq_add_moved`, the symmetric height `modified` is
$G_P+\tfrac12\sum_i t_i x_i$. This follows term by term from the two sign
choices and leaves every jump unchanged. Hence adjacent exponentials agree
on the wall. Smoothness follows by composing evaluation with the exponential,
which completes the family condition in `family_modified`.

## A chamber that maximizes every endpoint choice

Assume all $t_i\ge 0$. Each moved vertex $-G_P$ is a corner
$Y_P+\sum_{i\in s}t_i x_i$, with $s=\{i\mid\alpha_i\in P\}$. To prove the
reverse inclusion of projected convex hulls, suppose a projected corner
lies outside the hull of the projected moved vertices. This hull is closed
because its generating set is finite. Strict separation and the inner product
give a vector $w\in V$ whose pairing with the corner exceeds its pairing
with every moved vertex. Projection to $V$ leaves these pairings unchanged.

By `exists_parabolic_posSet_subset`, there is a chamber $Q$ containing every
root strictly positive at $w$. The [support inequality](CentralizerWeight.md)
`inner_le_of_posSet_subset` gives $\langle w,Y_P\rangle\le\langle w,Y_Q\rangle$.
For $\alpha_i\in Q$, `posSet_subset_iff_nonneg` gives
$\langle w,x_i\rangle=\langle\alpha_i,w\rangle\ge 0$. For $\alpha_i\notin Q$
the pairing is nonpositive. Thus $t_i e_i(Q)$ maximizes the pairing among
both endpoints, including ties. Adding the inequalities gives `corner_le`,
contradicting strict separation. `weight_moved` applies `projectedWeight_congr`
to the equal hulls. Neither distinctness of the roots nor nonvanishing of
their projections is needed.

## Extending the volume calculation to signed parameters

Fix a regular spectral form $\Lambda$ using [`rayFormula`](ChamberWeightProof.md).
The common translation above allows the twisted weight of `modified` to be
computed as `ray` for $G$, even when $-G$ loses positivity. For nonnegative
parameters `ray_moved_nonneg` evaluates this same ray using the positive
family $-G$ with zero translation. By [`weightHull`](WeightHullProof.md),
`rootHull` and [`segments`](SegmentVolumeProof.md) it equals the sum over
all subsets $s$ of

$$
 \operatorname{GramVol}\big((\operatorname{pr}_V x_i)_{i\in s}\big)
 \left(\prod_{i\in s}t_i\right)
 \operatorname{vol}_{V_s}\operatorname{conv}
 \{\operatorname{pr}_{V_s}Y_P\mid P\in\mathcal P\},
 \qquad V_s=V\cap\operatorname{span}\{x_i\mid i\in s\}^\perp,
$$

where $\mathcal P$ is the set of chambers. This is `piece` viewed in $\mathbb C$.

Now replace every $t_i$ by $t_i+r$. In `ray_polynomial` the evaluation
$\Lambda(G_P)$ becomes affine in $r$. The ray formula takes its power of
order $\dim V$ with chamber coefficients independent of $r$. On the other
side, `pieces_polynomial` uses the fixed Gram and projected volumes with
$\prod_{i\in s}(t_i+r)$. Both expressions therefore come from complex
polynomials. A lower bound $b$ for the finite range of the $t_i$ ensures
agreement for all $r\ge -b$. By `Polynomial.eq_of_infinite_eval_eq` the
polynomials coincide, and evaluation at $r=0$ gives `signedSegments`. Only
the nonnegative calculation uses a volume interpretation of the moved weight.

## Relation to the weight formulas

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, p. 194, use the spectral parameter divided by two in the
positive-root product. II.3.2, pp. 281–282, separates covolumes, signs and
products of logarithms for bases. Here the signs enter through the real
parameters, and the old projected volume remains in each term. The result
is a Euclidean calculation for the product family. The comparison with
Arthur, *The local behaviour of weighted orbital integrals*, §5, (5.5)–(5.7)
and Lemmas 5.3–5.4, pp. 248–249, concerns removing a common factor equal to
one at zero and obtaining polynomial expressions. The proof makes no claim
about limits of orbital integrals.

The source identifiers and SHA-256 fingerprints for these passages are
`moeglin-waldspurger-2016-twisted-stabilization-1`
(`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`)
and `arthur-1988-local-behaviour-weighted-orbital-integrals`
(`f8e6bb69531616bbb36b6170397a638ca5b9d0ee7eae42dc6bcc15412765e589`), respectively.
