# Whittaker criteria on compact-finite sections

`KPWhittakerCriteriaForKFiniteResidue` collects the two conclusions of Kazhdan and
Patterson, *Metaplectic forms*, Theorem II.2.5 (p. 122), for a fixed character
and a map θ on the submodule `kpArchimedeanFiniteEisensteinSections`.
For the cover of degree \(n\), both hypotheses concern the finite places
where \(|n|_v=1\).

* If the local Whittaker spaces have positive rank there, then for every
  nontrivial continuous character of the additive adele quotient some
  compact-finite section has image under θ with nonzero Whittaker coefficient.
* If the local Whittaker spaces have rank one there, they have rank one
  at every finite place.

`kpCompletionWhittakerCriteria` proves this predicate for a given exceptional
residue. It assumes smooth metaplectic automorphy
of the values of this residue, local isotypy at finite places and the semilocal
rank-one property on this submodule. The hypotheses on agreement with the
Eisenstein series and meromorphy are restricted to the same submodule.

The proof adapts the arguments of `KPThetaWhittakerCriteriaPartA`,
`KPThetaSemilocalWhittakerFactorizationReduction` and `KPThetaWhittakerCriteriaPartB`.
The point of the restriction is that all representation actions used on the
residue span come from finite places. Smoothness of the residue values supplies
continuity and rational invariance throughout.

* For nonvanishing, choose a finite place where the absolute value of the degree
  of the cover is one. An irreducible realization of the exceptional representation
  there has a nonzero Whittaker functional by hypothesis. The cuspidal piece
  theorem and local isotypy give a residue with nonzero Whittaker coefficient for
  each prescribed nontrivial continuous character of the additive adele quotient.
* For factorization, use the joint evaluation of intertwiners from the tensor
  product of the chosen local representations at the exceptional finite set.
  Schur's lemma and isotypy give injectivity and identify the range with the
  residue span. Semilocal rank one gives a common linear functional. If a coefficient
  is nonzero, its transformation law at each place gives the Whittaker law for
  that functional by cancellation. If they all vanish, use the zero functional.
* For uniqueness, at a place dividing the degree include the prescribed local
  realization among the tensor factors. Use the first part for the standard adelic
  character and apply `rank_kpWhittakerFunctionals_eq_one_of_range_eq_span` with
  the factorization just obtained. The other finite places are covered by the
  hypothesis of dimension one.

`kpThetaWhittakerCriteriaKFiniteProperties_of_inputs` applies
`mem_kpArchimedeanFiniteEisensteinSections` to identify the submodule with
the set of sections in the compact-finite residue theorem. It transfers the
Eisenstein agreement, meromorphy and residue conditions to that set, then
transfers smooth automorphy back to the submodule.

`kpThetaWhittakerCriteriaKFinite_of_inputs` specializes this argument to the
rational lift on the Hilbert-symbol cover of \(\mathrm{GL}_{r+1}\).
It takes `KPThetaFiniteComponentKFiniteStatement` and
`KPExceptionalResidueKFiniteStatement` at rank \(r+1\) and
`KPThetaSemilocalWhittakerRankOneKFiniteStatement` at parameter \(r\).
These three hypotheses imply `KPThetaWhittakerCriteriaKFiniteStatement`.
The restriction lemma `kpThetaWhittakerCriteria_of_kFinite` then gives
`KPThetaWhittakerCriteriaStatement` under the same three hypotheses.
