# Bounded constructibility of the extension by zero

The module `Langlands.Correspondence.Laumon.ZeroExtensionBoundedConstructible`, namespace
`Langlands.Henniart.Laumon`, proves that for an open immersion `j : U ⟶ X` into a scheme whose
underlying topological space is noetherian, the extension by zero `j_!` maps bounded
constructible complexes on `U` to bounded constructible complexes on `X`.

It imports `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructible` from
weil-conjectures.

## Setting

`Λ` is a commutative ring object in condensed abelian groups (`[MonObj Λ] [IsCommMonObj Λ]`).
Complexes live in the derived category of module objects over `condensedRingObj Λ U` on the
pro-étale site of `U`, and `boundedConstructible` is the weil-conjectures predicate: the
cohomology sheaves vanish outside a bounded range of degrees, and each is a constructible module
object. The extension by zero is the derived functor `D((j)_!open⟦Λ⟧)` of the exact functor
`(j)_!open⟦Λ⟧` on module objects. The module takes the derived categories of the local instance
`HasDerivedCategory.ofIsGrothendieckAbelian` (priority 20000), as the modules of this Library on
nearby cycles do.

## Contents

- `boundedConstructible_openImmersionLowerShriek_obj_of_noetherianSpace`: for schemes `U` and
  `X`, an open immersion `j : U ⟶ X` with `[TopologicalSpace.NoetherianSpace X]`, and `K` on `U`
  with `boundedConstructible (condensedRingObj Λ U) K`, the complex `(D((j)_!open⟦Λ⟧)).obj K` is
  bounded constructible over `condensedRingObj Λ X`.

## Proofs

**`boundedConstructible_openImmersionLowerShriek_obj_of_noetherianSpace`.** By
`mem_boundedConstructible_iff`, `K` has cohomology sheaves that are zero outside a range `[a, b]`
and constructible in every degree. Since `(j)_!open⟦Λ⟧` is exact, the derived functor commutes
with cohomology sheaves (`Functor.mapDerivedCategoryHomologyFunctorIso`), so the `i`-th cohomology
sheaf of `j_! K` is `(j)_!open⟦Λ⟧` of the `i`-th cohomology sheaf of `K`. Outside `[a, b]` it is
zero because `(j)_!open⟦Λ⟧` preserves zero objects (`Functor.map_isZero`). In every degree it is
constructible by the weil-conjectures lemma
`isConstructibleModuleObject_openImmersionLowerShriek_obj`. That lemma uses that `X` is a
noetherian topological space, which is the hypothesis of the theorem.

## Provenance

The proof is adapted from the proof of
`ProEtale.CondensedRing.boundedConstructible_openImmersionLowerShriek_obj` in weil-conjectures,
file `WeilConjectures/SixFunctors/ProEtale/ModuleObject/Derived/BoundedConstructible.lean`, commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`, SHA-256
`2847b54d76ea509c348702c8861708004c912257d46b8dba4e3717af22ea0770`, Copyright (c) 2026 Nailin
Guan, Apache License 2.0 (`licenses/WeilConjectures/LICENSE`). That lemma treats separated
schemes of finite type over a field `k` (objects of `Over (Spec k)`) and derives the noetherian
space from finite type. Here the noetherian space is a hypothesis and the schemes are arbitrary.
In the compactification application, finite type over the noetherian strict trait supplies the
noetherian topological space of the target chart.

## Axioms

The theorem reports exactly `propext`, `Classical.choice` and `Quot.sound` under
`#print axioms`.
