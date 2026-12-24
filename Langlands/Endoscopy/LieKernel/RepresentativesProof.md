# Finite transversals in regular Lie classes (proof)

The module `Langlands.Endoscopy.LieKernel.RepresentativesProof` proves
`Langlands.Endoscopy.LieKernel.RepresentativesStatement` (module
`Langlands.Endoscopy.LieKernel.Representatives`) as the theorem
`Langlands.Endoscopy.LieKernel.representatives`, in an arbitrary universe `u`. Its
first clause is the theorem `Langlands.Endoscopy.LieKernel.stableReps`, which proves
`StableRepsStatement.{u}`. Its second clause is the theorem
`Langlands.Endoscopy.LieKernel.toralReps` of the module
`Langlands.Endoscopy.LieKernel.ToralRepsProof`, which proves `ToralRepsStatement`.

## Statement

Let `F : Type u` be a nonarchimedean local field of characteristic zero and
`K : Type u` an algebraic closure of `F`. Let `G` be an affine group scheme over `F`,
locally of finite type, and let `x` be a rational Lie element with `Regular G x`. That
is, its Lie discriminant is nonzero and its full Lie-element centralizer is
represented by a maximal torus `j : T → G` defined over `F`. Then the set `stable G K x`
has a finite transversal of its `G(F)`-orbits indexed by `Fin n`
(`Orbits G (stable G K x)`). Here `stable G K x` is the set of rational Lie elements `y`
whose extension to `K` is conjugate to the extension of `x` under `G(K)`.

The second clause is the toral statement proved by `toralReps`. Every rational
realization of a regular pinned toral parameter is `Regular`. If the class
`stableToralClass` has a rational point, it has a finite transversal.

These are the finite orbit presentations used with the stable sums of
J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §1.1, and with
the stable classes of *L'endoscopie tordue n'est pas si tordue* (2006 manuscript),
§1.7.

## Proof of the first clause

The construction is the one of the module
`Langlands.Endoscopy.Weighted.RegularLieRepresentativesProof`, written for fields in
universe `u`. That module treats only fields in `Type`. The ingredients it uses from
`Langlands.Endoscopy.Weighted.GeometricLie`, `GeometricLieProof`,
`GeometricWeightProof` and `Langlands.Endoscopy.LocalDuality.TorusDualityProof` hold
in every universe.

1. Index set and points. The index set is the quotient
   `RationalClasses (Points K G) (extend K G x)`: the transporters `g ∈ G(K)` whose
   image `g • x` is Galois fixed, taken up to rational conjugacy. To a class `c` the
   file assigns the rational Lie element `endpoint K G x (classTransporter … c)`. This
   is the descent to `F` of `g • x` for the transporter `g` chosen in `c`. Both are
   private declarations of the file.
2. Transversal. The private theorem `stableClassPoint_representatives` shows that
   these points form a `LieOrbitRepresentatives` family for `stable G K x` whenever
   `K` is Galois over `F`.
   - Each point lies in `stable G K x` by `GeometricLie.extend_endpoint`.
   - A point `y` of `stable G K x` comes from some `g ∈ G(K)` with
     `g • x = y` over `K`. Then `g` is a transporter, and `y` is its endpoint because
     the descent map `GeometricLie.fixedEquiv` is injective. By
     `GeometricLie.rationalClass_eq_iff`, `y` is `G(F)`-conjugate to the point of the
     class of `g`.
   - If the points of the classes `i` and `j` are `G(F)`-conjugate, the classes agree,
     again by `GeometricLie.rationalClass_eq_iff`. This uses
     `StableOrbit.rationalClass_classTransporter`.
3. Finiteness. Write `Regular G x` as `⟨_, T, j, hT, hj⟩`. The torus `T` satisfies local
   duality, `(LocalDuality.torusDuality F K T hT.1).1`. The second clause of
   `GeometricLie.weight G x T j hj` then shows that the index set is finite. The
   rational classes inject into the first Galois cohomology of `T`, and that group is
   finite.
4. Reindexing. Enumerate the finite index set by `Fintype.equivFin`. The lemma
   `ToralRepsProof.reps_comp` shows that reindexing a transversal by an equivalence
   gives a transversal. This produces the `Orbits` structure indexed by `Fin n`.

The instances `IsSepClosure F K` and `IsGalois F K` needed in steps 2 and 3 follow
from `IsAlgClosure F K` and `CharZero F`. The proof uses no reductivity hypothesis on
`G`, and none appears in the statement.

## Assembly

`representatives` is the pair `⟨stableReps, toralReps⟩`.
