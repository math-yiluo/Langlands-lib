# Stable descent to a single proper Levi layer

`simpleLevi` proves `SimpleLeviStatement`, a criterion for the restrictions
in the graded argument of Arthur, *The Endoscopic Classification of
Representations*, §2.1, pp. 61–62, (2.1.11). It also applies to the simple
unitary coordinate of Mok, arXiv:1206.0882v5, §3.1, p. 44, (3.1.9),
under the stated geometric hypotheses.

Let $g$ be fixed by the symmetries of the top datum. In `Relates.value`
the symmetry evaluation formula on the stable quotient evaluates $g$ at
the paired point as the transition weight times the first evaluation.
Stable covariance at the centrally translated point then multiplies by the
inverse character. The result at the second point is exactly $a$ times
the first evaluation for the scalar $a$ in `Relates`.

Stable separation on the common regular locus now gives three consequences.

* At an irrelevant occurrence the ambient evaluation equals a multiple
  of itself with multiplier different from one. Cancellation forces zero,
  and the evaluation of the restriction is this ambient evaluation.
* For two occurrences of the same pair, identify the lower spaces along
  the equality of pair labels. On the common regular locus of the first
  occurrence, use the point of the second supplied by `SameOccurrence`.
  The inverse character in lower stable covariance is precisely the
  multiplier comparing the two ambient evaluations. This proves equality
  of restrictions after transport.
* For any lower symmetry, evaluate its action on the restriction at a
  common regular point. By `InducedSymmetries` the lower multiplier is the
  one comparing the two ambient points, so the restriction is fixed.

For cuspidality of a leading restriction, apply `TargetGeometry` and use
the detecting set of each further Levi. Two restriction evaluations give
one ambient evaluation. If this were nonzero, `avoids_of_ne` would exclude
all irrelevant Levi images, by the first consequence, and all higher-degree
images, by the filtration condition on $g$. This contradicts membership
in the detecting boundary. The nested restriction therefore vanishes,
as required for the stable cuspidal subspace.
