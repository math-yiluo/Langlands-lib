# Two sign conditions on the double exceptions

Fix a central character, a source and a family $\mathcal B$ of automorphic
subspaces. Use `HasExactExceptions` for the members with precisely the
specified finite set of lift failures, including nonzero elliptic star
values at those places.

* `HasNonnegativeTest` for $v,X,E$ requires, for every choice of local
  splitting and Haar measure, one Schwartz–Bruhat test $f$ supported in
  the elliptic power locus with $\chi_X(f)\ne0$ and
  $\operatorname{Re}(\chi_Z(f)/\chi_X(f))\ge0$ for every $Z\in E$.
  Here $\chi$ denotes the isotypic distribution at $v$.
* `HasSignCover` asks that for each pair $X,Y\in\mathcal B$ with exact
  exceptions $\{b\},\{w\}$ respectively, the members with exact exceptions
  $\{b,w\}$ be covered by two sets $E,F$. Require `HasNonnegativeTest`
  for $b,Y,E$ and $w,X,F$. Each reference lifts at the place where it is
  used when $b\ne w$. The sets can depend on the pair. No automorphic
  multiplicities enter the sign conditions.

## A sufficient condition using elliptic types

Assume unitary central action in the sense that the prescribed character
has norm one, finite local character lifts, and essentially square-integrable
source components at the distinct places $b,w$. In `hasSignCover_of_finite`
it suffices to cover the double exceptions by a set with
`HasFiniteEllipticTypes` at $b$ and one with `HasFiniteEllipticTypes` at $w$.
This requires the indicated components to lift to essentially
square-integrable representations, in addition to finiteness of their
isotypic characters. Restrict each set to the actual double exceptions.
`HasFiniteEllipticTypes.nonnegative` transports the chosen local target to
the given splitting. The reference has this target by
`globalLift_iff_target_isotypic`. Apply `HasFiniteEllipticTypes.avoiding`
to detect it and kill the whole indicated part of the cover.

## The criterion

`HasSignCover.no_pairedCancellation` applies for a finite quotient measure.
Given paired cancellation, choose the sets for the two marked single
exceptions. Use `isotypic_integral_span` at the first place and
`hasKPTraceSeparation_of_models` at both. For the tests provided by the two
sign conditions, `HasKPPairedTrace.double_negative` forces a double term
with both projections negative. Both traces are nonzero, so
`star_of_isotypic_test` supplies the two required star values. The
underlying subspace is therefore covered, contradicting one of the two
inequalities.

Under the source, measure, local lift, matched power and switching transfer
hypotheses of `uniqueFiniteLift_iff_pairedControl` at three distinct
auxiliary places, `uniqueFiniteLift_iff_signCover` characterizes the unique
finite lift by the existence of one complete orthogonal family of irreducible
subspaces with `HasLiftIsolation` and `HasSignCover`. The preceding
contradiction proves sufficiency. For necessity uniqueness already rules
out a single exception at $w$, since it would match at $a,b$ and almost
everywhere. Hence the sign condition in this direction is vacuous.
