# Finite transversals in regular toral classes (proof)

The module `Langlands.Endoscopy.LieKernel.ToralRepsProof` proves
`Langlands.Endoscopy.LieKernel.ToralRepsStatement` (module
`Langlands.Endoscopy.LieKernel.Representatives`) as the theorem
`Langlands.Endoscopy.LieKernel.toralReps`.

## Statement

Let `F` be a nonarchimedean local field of characteristic zero, `K` an algebraic
closure, `A : DiagramPinned F K` a group with Galois pinning data `A.pin`, and `X` a
regular toral point of its pinned datum (`ToralRegular X`: `X` is nonzero on every
root). Then:

- every `x` in `stableToralClass A.pin X` satisfies `Regular A.group x`, that is
  `RationalLie.RegularTorus x`: its Lie discriminant is nonzero, and its full
  Lie-element centralizer is represented by a maximal torus defined over `F`;
- if `stableToralClass A.pin X` is nonempty, it has a finite transversal of its
  `G(F)`-orbits (`Orbits A.group (stableToralClass A.pin X)`), indexed by `Fin n`.

These are the finiteness facts used with the stable classes of J.-L. Waldspurger,
*L'endoscopie tordue n'est pas si tordue* (2006 manuscript), §1.7, and with the
stable sums of *Le lemme fondamental implique le transfert* (1997), §1.1.

## Proof

The proof combines four results already in the Library.

1. Nonzero discriminant. For `x` in the class,
   `DiscriminantRatioProof.algebraMap_discriminant` gives
   `algebraMap F K (lieDiscriminant F x) = X.rootProduct`, the product of `X` over the
   roots. That product is nonzero because `X` is regular
   (`ToralRegular.rootProduct_ne_zero`), so `lieDiscriminant F x ≠ 0`.
2. Torus centralizer. The first clause of `Weighted.regularToralStabilizer` gives a
   maximal torus `j : T → G` over `F` that represents the full centralizer of `x`.
   Together with step 1 this is `RegularTorus x`.
3. Finite transversal. Fix `x` in the class. By step 2, `Weighted.regularLieRepresentatives`
   applies to `x`. It shows that the index set `lieClassIndices K G x` is finite, and
   that `lieClassPoint K G x` is a transversal (`LieOrbitRepresentatives`) of the
   rational orbits in `{y | LieConjugateOver K x y}`, the rational points that are
   conjugate to `x` over `K`.
4. The two sets agree. The third clause of `Weighted.stableToralClassRational` says
   that `y ∈ stableToralClass A.pin X ↔ LieConjugateOver K x y` for each `y`.
   Enumerating the finite index set by `Fintype.equivFin` turns the transversal of
   step 3 into one indexed by `Fin n`. The helper
   `ToralRepsProof.reps_comp` shows that reindexing a transversal by an equivalence
   gives a transversal.
