# Proof of projection at integral levels

`unipotentIntegralProjection` relates the rationally represented classes
of Arthur, *A measure on the unipotent variety*, Theorem 8.1 and p. 1273,
to the outside test of *A stable trace formula I*, §2, (2.6).

## Meeting the outside levels

At a finite place $v$ outside $S$, the theorem `Descent.IsHyperspecial.isOpen`
from `Descent.UnipotentLevelTest` shows that the hyperspecial subgroup is open.
It transports openness of the integral sections of a model through the
homeomorphism from base-changed points to points with coefficients in
$F_v$. Pull this subgroup back to the local component. The image $y$
of the rational unipotent element $x$ belongs to a compact subgroup by
`unipotentBounded`. In that subgroup the identity is a cluster point of
positive powers of $y$. Thus $y^N$ lies in the open subgroup for some
$N>0$.

In `local_return` consider the rational elements $x^{N^m}$ for
$m\geq 0$. They remain unipotent and give labels in the prescribed
finite set at $\{v\}$. Equal labels at $a<b$ give conjugate local
powers $y^{N^a}$ and $y^{N^b}$. Cancel the common positive power $N^a$
by `Component.Unipotent.isConj_pow_iff`. This gives a conjugate
$y^{N^{b-a}}$ of $y$ in the subgroup, since $N$ divides $N^{b-a}$.
Transport the conjugator back to the coefficient points.

In `meets_levels` choose the identity wherever the rational section
already lies in the level and at all places of $S$. Rational sections
are integral almost everywhere, and the given levels contain the
integral levels almost everywhere. Hence these choices assemble to
an adelic point. For a representative over a unipotent label,
`rationalUnipotentOrbit` removes its central unit and transfers this
outside test back to the entire Jordan pair.

## Projection

By `unipotentCentralProjection` there is at most one row in the
invariant expansion, and its existence is equivalent to an orbital
representative meeting the levels. Such a representative gives
ellipticity by `unipotentClass`. Conversely `unipotentLabelEquivalence`
provides a representative at an elliptic unipotent label, and the
outside test just proved applies.

For the finite raw family, injectivity of the given equivalence gives
uniqueness of the index for a unipotent factor. Surjectivity supplies
an index for every row because its factor is rational. Together with
the assumed comparison of the raw coefficients and measures, these
are the inputs of `unipotentCentralProjection` for the projected sum.
If $b$ represents $e$, `unipotentClass` identifies equality of orbital
labels with equality of factor classes. All coordinates at $e$ except
that of $b$ therefore vanish. Its coordinate is the orbital ratio, so
the sum equals $a_b\,P.\mathrm{ratio}(b)$.
