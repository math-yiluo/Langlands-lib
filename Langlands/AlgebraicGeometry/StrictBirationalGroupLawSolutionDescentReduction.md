# Descent of solutions of strict birational group laws: reduction to uniqueness and effectivity

The module `Langlands.AlgebraicGeometry.StrictBirationalGroupLawSolutionDescentReduction` states
and proves that two published propositions of the Library imply
`Langlands.AlgebraicGeometry.StrictBirationalGroupLawSolutionDescentStatement`.

## The proposition

`StrictBirationalGroupLawSolutionDescentReductionStatement.{u}` is the implication

`BirationalGroupLawSolutionUniquenessStatement.{u} →`
`GroupScheme.Descent.DvrSmoothGroupSchemeDescentStatement.{u} →`
`StrictBirationalGroupLawSolutionDescentStatement.{u}`.

- `Langlands.AlgebraicGeometry.BirationalGroupLawSolutionUniquenessStatement` (Bosch,
  Lütkebohmert and Raynaud, *Néron Models* (1990), §5.1 Proposition 3): any two solutions of a
  birational group law on a smooth, separated, faithfully flat scheme of finite type over an
  arbitrary base have a unique isomorphism of group schemes agreeing with the embeddings.
- `Langlands.GroupScheme.Descent.DvrSmoothGroupSchemeDescentStatement` (BLR §6.5 Theorem 1,
  group case): Čech descent data on smooth separated group schemes of finite type along a
  faithfully flat extension of discrete valuation rings are effective, and the descended group
  is smooth, separated and of finite type.
- `Langlands.AlgebraicGeometry.StrictBirationalGroupLawSolutionDescentStatement` (BLR §6.5
  Corollary 2, descent step): if strict birational group laws over strictly henselian discrete
  valuation rings have solutions on their strict domains, so do those over every discrete
  valuation ring.

The theorem `strictBirationalGroupLawSolutionDescentReduction` proves the proposition. The module
does not prove either premise.

## The proof

Given the two premises and the strictly henselian case, let `R` be a discrete valuation ring,
`f : X ⟶ Spec R` smooth, separated, locally of finite type, quasi-compact and surjective, `m` a
birational group law on `f` and `X₀` an `R`-dense open on which `m` is strict.

1. `Langlands.CommutativeAlgebra.strictHenselianDvrExtension` gives a faithfully flat
   `R`-algebra `R'` in the same universe which is a Henselian discrete valuation ring with
   separably closed residue field. The morphism `p : Spec R' ⟶ Spec R` is flat and surjective
   (Mathlib's `flat_and_surjective_SpecMap_iff`) and quasi-compact.
2. The base change `m.baseChange` of `m` to `X ×_S Spec R'` is strict on the preimage of `X₀`
   (`BirationalGroupLaw.IsStrictOn.baseChange`), and this preimage is `R'`-dense
   (`FibreGenerizationDense.of_isPullback`); these are proved in
   `Langlands.AlgebraicGeometry.BirationalGroupLawBaseChange`. The strictly henselian case gives
   a solution `σ` with that domain.
3. The uniqueness premise gives the descent datum
   `DescentDatumConstruction.descentDatum` on `σ.group`
   (`Langlands.AlgebraicGeometry.BirationalGroupLawDescentDatum`), whose overlap isomorphism
   agrees with the embeddings.
4. The effectivity premise, applied to `R → R'`, `σ.group` and this datum, gives a solution `s`
   of the datum whose group is smooth, separated and of finite type over `R`.
5. `SolutionDescent.solution` (`Langlands.AlgebraicGeometry.BirationalGroupLawSolutionDescent`)
   descends the embedding of `σ` and gives a solution of `m` with domain `X₀`.

## Provenance

This is the proof of BLR §6.5 Corollary 2, printed pp. 157–158 (literature ID
`bosch-lutkebohmert-raynaud-1990-neron-models`, file SHA-256
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`; printed page `p` is PDF
page `p + 7`): base change to a strict henselization, the solution there (5.2/3), the extension
of the canonical descent datum of `U ⊗_R R'` to `G'` by uniqueness over `R' ⊗_R R'` (5.1/3) with
the cocycle condition by the same argument, and Theorem 6.5/1. Any faithfully flat strictly
henselian extension serves, since Theorem 6.5/1 applies to every faithfully flat extension of
discrete valuation rings.
