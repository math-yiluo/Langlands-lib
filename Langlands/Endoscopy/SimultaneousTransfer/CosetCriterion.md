# Proper Levi comparison by transport of individual solutions

`LocalFamily.Transitions.nonarchimedean_iff_of_cosets` gives a criterion for
`NonarchimedeanStatement` on the family with the prescribed transition
actions. Assume row laws, coherence of the source measures, compatibility,
source and target geometry of the grading, source germs, ambient elliptic
inversion and local comparison, and slice variation on ambient elliptic
coordinates. At each proper representative assume `CosetComparison` and
slice variation on its pair coordinates. Then the statement is equivalent
to solvability of the local indicators at the singular sources of every
ambient elliptic coordinate.

`CosetComparison` records the coset description of one representative,
the equivalence of its elliptic row equations with the transported pair
equations, elliptic inversion and local comparison for this representative.
It places no separate existence or stability requirement on the domain
of elliptic transfer.

* For detection, take a class in the source cuspidal piece with generic
  zero solutions in all its pair coordinates. Slice variation and local
  constancy upgrade those solutions to all rows. The source class is
  Weyl invariant, so the source translate for each coset has the same
  zero solution. Transport in reverse gives zero solutions on all elliptic
  coordinates of the representative. Inversion on its cuspidal subspace
  and injectivity of the source identification give the claim.
* For lifting, the coset description and the equivalence of individual
  solutions imply Weyl stability of the domain by `WeylSolutions`.
  `LeviRows.lift_fixed` now realizes the fixed stable cuspidal tuple.
  Restricting its solutions gives generic lifting. This step needs no
  variation hypothesis on the proper pairs.
* The two geometric leading term results of `DomainGeometry` and these
  generic properties supply the proper inputs of `DomainCriterion`.

This is a derivation from the organization by Levi subgroups and Weyl
cosets in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.3.4, pp. 62–63, I.4.2, p. 76 and I.4.11(i)–I.4.12,
pp. 95–97. The geometric and analytic hypotheses, including local comparison
on the representatives, still require verification for a given family.
