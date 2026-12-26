# Proof of separation and absolute convergence from canonical traces

`canonicalSeparation` proves `CanonicalSeparationStatement`, the reduction of
the height-zero formula and of the fixed-radius sum in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, pp. 1204–1206,
to the canonical discrete trace hypotheses on the group and on one finite list
of Levi groups. The proof combines the results of `fullSeparation`, `traceCriterion`,
`InducingParabolic.inducingTrace` and `uniformSeparation`.

## Any proper family

`ProperFamily.separates_of_traces` proves `ProperFamily.Separates` for an
arbitrary proper family `R` from `ProperFamily.HasCanonicalTraces`.

* For each label `l`, `InducingParabolic.inducingTrace`, applied to the
  normalized inducing space of `R.P l` with its right action and to the
  canonical trace hypothesis on the Levi group of `R.P l`, gives
  Hilbert–Schmidt tests and a counted discrete spectrum on that source.
* `traceCriterion` turns the ambient canonical trace hypothesis and these
  Hilbert–Schmidt tests into `SeparatesAtEveryLabel`. The finite enumerations
  it chooses agree with the given ones because `Fintype` is a subsingleton,
  and `ProperInputs` is a proposition.
* For the radius formula, `nonempty_countedSpectrum_iff_canonicalTraceClass`
  gives a counted discrete spectrum for the canonical quotient, and
  `characterSpectrum` shifts it and the source counts by the split character
  `B.ξ`. The proof applies `fullSeparation` with these counts to the singleton
  family of tests indexed by `Unit`.
* If some label occurs, `fullSeparation` at that reference label `j` gives the
  absolute summability and the sum `atRadius` with all coefficients formed
  from the proper terms assembled at `j`.
  `ProperFamily.coefficient_independent` with `standardAtZero` shows that a
  coefficient at a label does not depend on the label at which the proper
  terms were assembled. This replaces each summand by the coefficient with
  the terms assembled at the summand's own label, and, applied twice inside
  the defining sum of `atRadius`, replaces the reference label `j` by any
  label `s`.
* If no label occurs, the set of invariant pairs at the radius and the set of
  labels at the radius are both empty, so both sums are zero.

## Twisted families

`ProperFamily.separatesTwist_of_traces` takes the family `T` supplied by
`SameSourceSeparation`. Its list of Levi groups `T.M` equals `R.M`, so the
canonical trace hypotheses of `R` transport along this equality to those of
`T`, and `separates_of_traces` applies to `T`.

## The statement

`canonicalSeparation` takes from `uniformSeparation` the induction data in the
prescribed dimension, the common Iwasawa compact, the proper family of the
ordinary datum and, for every algebraically induced twist with continuous
character trivial on rational points, a family with the same Levi groups,
parabolics and untwisted actions. The two results above then give both
conclusions. The pinned case for `GL_n` is handled in the same way with the
pinned datum `Pinned.datum F n hn`.
