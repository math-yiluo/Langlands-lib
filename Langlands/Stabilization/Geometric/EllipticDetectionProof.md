# Recovering the elliptic coefficients

`ellipticDetection` proves `EllipticDetectionStatement`. The general
assertion is the private theorem `criteria`. It follows the variation
argument of James Arthur, *A stable trace formula I. General expansions*,
Lemma 7.2 on pp. 95–97, and treats the two directions of each
equivalence in `EllipticCriteria` separately.

## From coefficients to forms

In both equivalences the coefficient condition implies the condition on
forms by `geometricExpansion`. The covering input comes from
`C.EllipticInputs`. `localization` converts admissibility of an elliptic
index into admissibility of the locus of its part, and back.

## From forms to coefficients

On a part $p$ let $d_p$ be the invariant input minus the weighted proper
sum (`difference`). Set $d'_p=d_p$ when the locus of $p$ is admissible and
$d'_p=0$ otherwise (`visible`).

* Every part with $d'_p\ne 0$ lies in `activeEllipticParts` (`active`).
  This set is locally finite (`finite_active`). The invariant inputs are
  locally finite by the support hypothesis `C.FormSupport elliptic`, and
  the lower fibres by `properExpansion`. So the family $d'$ is finite on
  supports (`finite_visible`).
* An admissible test $g$ can meet only parts with admissible loci. A point
  of its support in the locus of $p$ has the same Weyl tuple as every point
  of that locus (`same_tuple`, from `WeylConstant`). Admissibility of the
  support of $g$ therefore passes to the locus. Hence on $g$ the sum of the
  $d'_p$ equals the sum of the $d_p$. Both input sums have finite support
  on $g$, so this sum equals the invariant form at $g$ minus the proper
  sum at $g$ (`admissible_sum`).
* For an arbitrary test $f$ take its admissible replacement $g$ from
  `D.AdmissibleReplacement C.activeEllipticParts`. The support of $f-g$
  misses the locus of every active part. So the sum of the $d'_p$ on $f$
  equals the invariant form at $g$ minus the proper sum at $g$. If $f$ is
  stably null, so is $g$ (`replace`).

The two converse directions follow.

* **First equivalence.** For a quasi-split group the coefficient identity
  holds unconditionally by `coefficientRecursion`. Otherwise the
  endoscopic form is the proper sum. Equality of the two forms on
  admissible tests then makes the sum of the $d'_p$ vanish on every test.
  Ordinary variation (`D.LocalVariation orbital`, through `localization`)
  forces every $d'_p$ to vanish. On an admissible index this is the
  equality of the endoscopic and invariant coefficients.
* **Second equivalence.** For a quasi-split group, stability of the
  residual makes the sum of the $d'_p$ vanish on every stably null test,
  because the replacement of a stably null test is stably null. Ordinary
  variation and the stable basis criterion `D.StableSpan` then make the
  off-stable coordinates of every $d'_p$ vanish. On an admissible index
  outside the stable subset this is the vanishing of the coefficient.

## The Hecke specialization

Here the proof derives the replacement hypothesis from the hypotheses of
`admissibleReplacement` and then applies `criteria`. That theorem needs
local finiteness of `activeEllipticParts`, which is `finite_active`. It
also needs a rational Weyl tuple on each active part (`rational`). For
such a part, admissibility of its locus passes to the singleton of that
tuple.

* A nonzero invariant input gives a global elliptic index on the part,
  hence a rational point of a component in its locus. Its Weyl tuple is
  the localization of a polynomial over the number field by
  `GlobalKGroup.weylTuple_rationalAt` (`rational_invariant`).
* A nonzero lower fibre gives an admissible lower elliptic source index
  whose image is an admissible index on the part. `EllipticImagePolynomials`
  gives a point of the locus with a diagonal Weyl tuple.

In both cases `same_tuple` extends the equality from that point to the
whole locus (`from_point`). Ordinary variation comes from the first
assertion of `testMultipliers`, and the stable basis criterion from
`RegularNormalization.stableSpan` applied to the stable basis. The
conclusion pairs the admissible replacement with `criteria`.
