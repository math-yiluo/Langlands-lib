# Derived evaluation on an open subset

`Langlands.Cohomology.OpenDerivedEvaluation` shows that the right derived
functors of taking sections over an open `U` of a topological space `X` are the
ordinary sheaf cohomology of the restriction to `U`, for sheaves of modules over
a commutative ring `R` (spaces and rings in one universe `u`).

## Main declarations

- `restrict U R`: restriction of sheaves of `R`-modules from `X` to the subspace
  `U`, the sheaf pullback along the open embedding.
- `evaluation U R`: sections over `U`.
- `extensionByZero U R`: the sheafification of the left Kan extension along the
  functor of opens induced by the inclusion of `U`
  (`Langlands.Sheaf.SiteDirectImage.inverseImage`), and
  `extensionByZeroAdjunction U R : extensionByZero U R ⊣ restrict U R`.
- Instances: `extensionByZero U R` preserves finite limits; `restrict U R`
  preserves injective objects, finite limits and finite colimits; `restrict U R`
  and `evaluation U R` are additive.
- `evaluationIso U R`: sections over `U` are naturally the global sections of the
  restriction.
- `rightDerivedEvaluationIso U R n`: a natural isomorphism from the `n`-th right
  derived functor of `evaluation U R` to `restrict U R` followed by the ordinary
  cohomology functor `TopologicalDerivedSections.ordinaryCohomology` of `U` in
  degree `n`.

## Proof

For an open `V` of `X`, the comma category computing the left Kan extension at
`V` has a final functor from the discrete category indexed by proofs of
`V ≤ U`: when `V ≤ U` the preimage of `V` in `U` gives a terminal object, and
otherwise the category is empty. Hence these colimits are finite discrete
colimits of modules, which are exact, so the left Kan extension preserves
finite limits (through the Library's pointwise formula `lanEvaluationIso`).
Sheafification preserves finite limits as well, so extension by zero is left
exact. Being a right adjoint to a functor preserving monomorphisms,
restriction preserves injective objects and finite limits; it preserves finite
colimits because it is isomorphic to the topological pullback, a left adjoint.

The image of the top open of `U` is `U`, which gives `evaluationIso`. Since
restriction is exact and preserves injectives, the Library's composition
comparison `DerivedComparison.rightDerivedCompIso` turns `evaluationIso` into
`rightDerivedEvaluationIso`.
