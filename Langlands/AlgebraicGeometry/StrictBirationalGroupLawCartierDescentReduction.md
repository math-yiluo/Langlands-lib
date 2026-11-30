# Descent of strict birational group-law solutions from Cartier complement ampleness

## Statement

`strictBirationalGroupLawSolutionDescent_of_cartierComplementAmple` proves
the implication

`DvrCartierComplementAmpleStatement.{u} → StrictBirationalGroupLawSolutionDescentStatement.{u}`.

The premise `Langlands.GroupScheme.Descent.DvrCartierComplementAmpleStatement`
says the following. Let `R` be a Henselian discrete valuation ring with
separably closed residue field, and `G` a smooth, separated, quasi-compact
group scheme over `Spec R`. Let `U` be an affine open of `G` that is dense
in every fibre, and `D` an effective Cartier divisor on `G` whose support
is the complement of `U`. Then the line bundle of `D` is ample. The
conclusion says that solutions of strict birational group laws over
strictly Henselian discrete valuation rings give solutions, with the same
domain, over every discrete valuation ring (see the page of
`StrictBirationalGroupLawSolutionDescentStatement`).

## Proof

Let `f : X → Spec R` carry a birational group law that is strict on a
fibre-dense open `X₀`, with `f` smooth, separated, faithfully flat and
locally of finite type, and quasi-compact.

1. `Langlands.CommutativeAlgebra.separableStrictHenselianDvrExtension`
   gives a faithfully flat extension `R → R'` of discrete valuation rings
   with `R'` Henselian with separably closed residue field, and with
   separable extension of fraction fields. Let `p : Spec R' → Spec R` be
   the induced map, which is flat and surjective.
2. The base change of the law along `p` is strict on the base change of
   `X₀`, which is again fibre-dense. The hypothesis of the target
   proposition gives a solution `σ` over `R'` with this domain. Its group
   is a smooth, separated, quasi-compact group scheme `G` over `Spec R'`.
3. The uniqueness theorem `birationalGroupLawSolutionUniqueness` gives the
   descent datum `D` on `G` along `p` constructed in
   `BirationalGroupLawDescentDatum`. Its overlap isomorphism agrees with
   the two base changes of `σ`.
4. `SolutionDescent.exists_fibreDense_effectiveSolutionOpen` shows that
   the image `W` of the solution embedding is a fibre-dense open of `G`
   with a cartesian quotient for `D` (an `InvariantOpenQuotient`). That
   is, `W` is invariant under the Čech relation of `D` and is the base
   change along `p` of a scheme over `Spec R`, compatibly with the
   relation. `InvariantOpenQuotient.exists_fibreDense_affineOpen` of
   `DvrInvariantAffineOpen` gives an affine open `V ⊆ W`, dense in the
   fibres of `W`, again with a cartesian quotient. Hence `V` is invariant
   under the relation and dense in every fibre of `G`.
5. `Datum.exists_invariantCartierComplement` of
   `DvrInvariantCartierComplement` gives an effective Cartier divisor `Z`
   on `G` with support the complement of `V`, whose ideal has equal
   pullbacks along the source and target of the Čech relation of `D`.
6. The line bundle of `Z` carries the equivariant structure
   `Datum.equivariantCartierLineBundle` of `InvariantCartierLineBundle`.
   It is ample by the premise, applied to `R'`, `G`, `V` and `Z`.
7. `Datum.exists_fpqcSolution_of_equivariant_ample` descends `G` with its
   descent datum to a group scheme over `Spec R`. `SolutionDescent.solution`
   descends the solution embedding and the law comparison along the same
   cover, giving a solution of the original law with domain `X₀`.

This follows Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990),
§6.5 Corollary 2 and proof, printed pp. 157–158, and the dense-open proof
of Theorem 1, printed p. 160. The ample line bundle step is §6.4
Proposition 2, printed pp. 153–154.
