# One finite height cutoff for the two Levi expansions

`twistedFiniteLink` proves [TwistedFiniteLinkStatement](TwistedFiniteLink.md).
Let $t$ be the stable parameter on the bottom twisted Levi $M$, and let
$h$ be the height in those coordinates. If $\Omega$ carries $d$, any finite
set $s$ containing $t(\Omega)$ works simultaneously for all rows and tests.
The row at $L$ uses the finite set of heights
$$
H_L(s)=\{p_{M,L}(h(y))\mid y\in s\},
$$
where $p_{M,L}$ is the affine projection. `Finset.image` counts each height
once, even when several parameters project to it.

## Presentation and boundary points

For each parameter $y$, `JordanParameter.finiteOrbits` uses the chosen
representatives over the semisimple fibre to cover the full fibre
$t^{-1}(\{y\})$ by finitely many rational orbits. The first clause of
[MeasuredSpanningLaws](Weighted/MeasuredSpanningStatement.md) therefore
applies to the continuous invariant $t$. It gives the same finiteness for
each rational orbit closure. The second clause, with unitarity and the
alignment hypotheses, gives `PointMeasures.Presentation`. This includes
generation on the closure of a carrying set and preservation of linear
relations by every point form. With this presentation,
[twistedInvariant](TwistedInvariantProof.md) gives the unique invariant
family, its point height identity and both expansions.

By `Carried`, finitely many rational orbits cover $\Omega$. Invariance of
$t$ makes $t(\Omega)$ finite. For any $s$ as above, $t^{-1}(s)$ is closed
by continuity and the $T_1$ property of the parameter space. Thus it
contains $\overline{\Omega}$, including all points needed for generation.
For such a point $p$, `StableCoordinates.factor` and the affine identity in
[leviHeightLaws](Weighted/LeviHeightProof.md) give
$$
H_L(j_L(p))=p_{M,L}(H_M(p))=p_{M,L}(h(t(p)))\in H_L(s).
$$

## Restriction of each row

Write $c_a$ for `component a` and $\iota$ for `ofCompact`. For any finite
set of heights $S$ and $a\in S$, `keep_component` proves
$$
c_a\left(\iota\sum_{b\in S}c_b q\right)=c_a q.
$$
By `orbitalQuotient` it suffices to compare all orbital evaluations.
[eval_component and eval_ofCompact](OrbitalExtensionProof.md) show that
$c_a$ multiplies each evaluation by the indicator of height $a$ and
$\iota$ preserves it. At height $a$ only the summand $b=a$ survives.
At every other height the outer indicator vanishes on both sides.

Apply this identity with $S=H_L(s)$ and $a=H_L(j_L(p))$. The point
height identity applied to both arguments shows that the row on the
generator at $p$ has the same value on $q$ and on the included restriction.
`Submodule.span_induction` extends this equality to $d$ by linearity.
Substitution in each summand gives the restriction formulas for the
ordinary maps and for compact theta with the same $s$.

## Source of the formulas

This cutoff is a consequence of the formulas in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*. Volume 1 gives the
linear extension in II.1.5 (p. 196), the invariant recursion in II.1.6
(pp. 197–198) and the height multiplier identity in II.1.7(1) (p. 198).
Volume 2 gives the compact recursion in VIII.1.9(1) (p. 954) and its
expansion in ordinary invariant rows in VIII.1.9(3) (p. 955).

- `moeglin-waldspurger-2016-twisted-stabilization-1`, PDF pp. 224–226,
  SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
- `moeglin-waldspurger-2016-twisted-stabilization-2`, PDF pp. 394–395,
  SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
