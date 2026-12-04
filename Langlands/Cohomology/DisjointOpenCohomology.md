# Ordinary cohomology on a finite disjoint open cover

`Langlands.Cohomology.DisjointOpenCohomology` (namespace
`Langlands.Cohomology.DisjointOpenSections`) computes the ordinary sheaf
cohomology of a space covered by finitely many pairwise disjoint opens as the
product of the cohomologies of the restrictions to the members.

## Setting

`X` is a topological space, `R` a commutative ring (both in universe `u`),
`I : Type u` finite and `U : I → Opens X` a family with
`hU : Pairwise fun i j => U i ⊓ U j = ⊥` and `h : iSup U = ⊤`.

## Main declarations

- `discreteModuleLimitIso R T`: for a diagram `T` of `R`-modules indexed by a
  discrete category `Discrete I`, the limit is the product module
  `∀ j, T.obj ⟨j⟩`, with `discreteModuleLimitIso_hom_apply` computing its
  components by the limit projections. This declaration does not use finiteness.
- `disjointOpenCohomologyIso R U hU h F n`: for a sheaf `F` of `R`-modules on
  `X`, an isomorphism from `(TopologicalDerivedSections.ordinaryCohomology X R n).obj F`
  to the product over `j` of
  `(TopologicalDerivedSections.ordinaryCohomology (TopCat.of (U j)) R n).obj
  ((OpenDerivedEvaluation.restrict (U j) R).obj F)`.

## Proof

The Library isomorphism `disjointCoverSectionsIso` identifies global sections
of `F` with the product of its sections on the members. This is a natural
isomorphism between global sections and the composite of the family of
evaluation functors (a functor to `Discrete I`-diagrams) with the limit functor.
Finite products of modules are exact and the limit functor is additive, so the
Library comparison `DerivedComparison.rightDerivedCompIso` moves the limit past
the right derived functors: the derived functors of global sections are the
limit of the derived functors of the family. Evaluating the family at one
member is exact, so its derived functor at `j` is the derived evaluation on
`U j`, which `OpenDerivedEvaluation.rightDerivedEvaluationIso` identifies with
the ordinary cohomology of the restriction. Finally `discreteModuleLimitIso`
writes the limit as a product module.
