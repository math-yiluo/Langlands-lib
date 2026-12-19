# Recovering restricted labels from ambient labels

Let $P,Q$ be two graded fields with the same coefficient field $k$.
`SameGradedTerm P Q x y` says that $x$ and $y$ have the same valuation
and equal reductions at all depths where both belong to the filtration
piece. Equal nonzero reductions at a common depth suffice. The kernel
condition identifies this depth with each valuation, and all reductions
at smaller depths vanish.

`HasToralLabel.restrict_eq` proves a comparison underlying the right
square in Waldspurger, *Endoscopie et changement de caractéristique*,
Lemma 8.3.1, manuscript pp. 67–68, and diagram (1) of *Intégrales
orbitales pondérées*, §8.4, p. 1814. Suppose the character lattices of
$H,D$ are identified by $e:X^*(H)\to X^*(D)$ taking each root of $H$
to a root of $D$, and $|W_H|$ is a unit in $k$. If two toral points
over the two fields have the same list for $D$, then the lists for
their restrictions along $e$ agree whenever these lists exist. This
statement concerns representatives before taking the Levi Weyl quotient.

The following argument uses root values to compare successive
projections.

1. `ToralSteps.sameGradedTerm` follows an active root along the
   common list. At every step where the leading vector kills it,
   projection preserves its value. It must eventually have nonzero
   reduction, since an empty list has no active roots.
2. `derivedToral_eq_zero` shows that a vector in the derived summand
   annihilating all active roots vanishes. It is invariant under the
   generating reflections by the reflection formula, hence under their
   group. For each character the sum of all its translates is fixed
   by those reflections. Evaluating on that sum gives zero by the
   derived condition and also the order of the group times the original
   value. The order divides $|W_H|$. Subtraction gives `derivedToral_ext`.
3. A leading vector of a point in the derived summand belongs to
   the corresponding graded derived summand. Two such points with
   matching active root terms have the same leading depth. Otherwise
   at the smaller depth all active root coefficients vanish, contradicting
   detection and nonvanishing. The leading vectors then agree by
   `derivedToral_ext`. The active roots still remaining keep their
   values under projection. Induction proves equality of the tails,
   including the case where one is empty.
4. Initially the vector need not lie in any derived summand. The full
   first coefficient transports along $e$ by `ToralLeading.precomp`, and
   uniqueness of a leading vector identifies it on both sides. After
   that step the preceding argument applies to the smaller root system.
   If the ambient list was empty both points were zero, hence there
   can be no leading vector on restriction.
