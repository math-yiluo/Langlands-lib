# Transport of matching Jordan–Hölder factors through an exact functor

This module supports the implication (i) ⇒ (iii) of the Theorem of Renard 2026, VI.5.4,
where the maximal-Levi case is induced up through an intermediate parabolic (
"comme `r_Q = r_{Q∩S} ∘ r_T` et `i_P = i_T ∘ i_{P∩S}`, on en déduit (iii)", printed p.175 /
PDF p.181). It is pure representation-category algebra and adds no source assertion.

## Results

The groups `G` and `H` carry arbitrary topologies; carriers share one universe `uV`, as
required by the published exactness predicate
`Derivative.Mirabolic.MapsShortExactIntertwiners`.

- `hasFiniteLength_of_isSubquotient`: an actual subquotient of a smooth representation of
  finite group-algebra length has finite length (Mathlib's `IsFiniteLength.of_injective`
  and `IsFiniteLength.of_surjective` through the published presentation
  `SmoothRep.isSubquotient_iff_exists`).
- `hasFiniteLength_of_iso`: finite length is invariant under isomorphism (the published
  `repAsModuleEquiv` and Mathlib's `LinearEquiv.isFiniteLength`).
- `preservesZeroMorphisms_of_mapsShortExactIntertwiners`: an exact functor preserves zero
  morphisms. The zero map `A → B` factors through the zero subrepresentation of `A`, whose
  image is zero by `subsingleton_obj_of_subsingleton` (module
  `ExactFamilyLengthTwoMatching`).
- `haveSameJordanHolderFactors_map_of_mapsShortExactIntertwiners`: if
  `HaveSameJordanHolderFactors A B` and the exact functor `J` sends every actual
  subquotient of `A` to a representation of finite length, then
  `HaveSameJordanHolderFactors (J A) (J B)`.

## Proof of the transport

Take the matched composition series `s` of `A` and `t` of `B` with permutation `e`. The
published `ObjectRepFiltration.exactSmoothImage` gives filtrations of `J A` and `J B` of the
same length, and `exactSmoothImageGradedIso` identifies their grades with `J` applied to
the actual smooth grades of `s` and `t`. The matching equivalence of the `i`-th grade of
`s` with the `e i`-th grade of `t` gives, through `J`, an isomorphism between the
corresponding image grades. Each image grade has finite length (it is `J` of a subquotient
of `A`), so it has a composition series (published
`exists_hasCompositionSeriesLength_of_isFiniteLength`), and the published
`FactorMatchingProof.haveSameJordanHolderFactors_of_equiv` matches the two image grades.
The published `gradedJordanHolderRefinement` assembles the grade-wise matchings.
