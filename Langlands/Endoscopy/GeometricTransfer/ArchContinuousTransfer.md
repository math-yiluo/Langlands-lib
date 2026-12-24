# Continuity of transfer between archimedean orbital quotients

The fixed-measure map `continuousTransferOfRaw` is the linear map
`transferOfRaw` from `ArchRawMatching` equipped with a proof of continuity.
For a raw match $f,g$ it takes the invariant class of $f$ to the stable
class of $\operatorname{twistDet}(N)g$. Its hypotheses include the source
and stable absolute convergence conditions, equality of the discriminant
roots on the chosen representatives, existence of raw matches, continuity
of the stable orbital functions in the regular variable, and density of the
matching rows. The real models of the source and auxiliary Lie groups are
finite dimensional.

More generally, `continuous_transfer` proves that any linear map satisfying
the matching rows is continuous if those rows determine the stable quotient.
`unique_continuous_transfer` gives existence and uniqueness for normalized
matches when density and regular-variable continuity give determination.

The argument uses the quotient topologies from `ArchQuotients`. Choose
compact exhaustions of the source and of the group downstairs on the target.
`invariantStages`, `individualStages` and `stableStages` supply countable
covers of the test spaces by Fréchet stages. `ArchStageComplete` supplies
completeness, using continuity of the auxiliary projection. The estimates
of `ArchIntegralContinuity` give continuity of orbital forms in the test
variable from absolute convergence. For `finalTo_stable`, local convexity
of the auxiliary test topology descends to the quotient, so the inductive
limit property applies to maps into the stable quotient. `ArchContinuity`
then gives continuity stage by stage using closed comparison graphs for
the matching rows, and hence on the quotient.

This is a derived proof for the transfer and topology in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.2–4, pp. 29–35 and I.5.2, pp. 120–122.
