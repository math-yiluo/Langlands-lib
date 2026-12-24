# Lifting a Galois-stable class to a coset of the derived group

This module proves `Langlands.Stabilization.Elliptic.BorelTorusCosetLiftStatement`, stated in
`Langlands.Stabilization.Elliptic.StableClassRationalSteps`, as the theorem
`Langlands.Stabilization.Elliptic.borelTorusCosetLift`.

## Statement

Let `F` be a number field and `G` a quasi-split connected reductive group over `F` whose
derived group is simply connected, and fix a choice `a` of the derived group `D` with its
inclusion `D → G`. Let `y ∈ G(F̄)` be a point whose geometric conjugacy class is stable under
`Gal(F̄/F)`. Then there are a geometric Borel subgroup `B ⊆ G` defined over `F` and a maximal
torus `T ⊆ B` defined over `F` (so `(B, T)` is a Borel pair), together with `t ∈ T(F)` and
`x ∈ D(F̄)`, such that `y = t · x` in `G(F̄)`.

This is the first step in the proof of Theorem 4.1 of R. E. Kottwitz, *Rational conjugacy
classes in reductive groups*, Duke Math. J. 49 (1982), 785–806 (printed pp. 791–793). There a
Galois-stable class is first moved into a coset `tD` with `t` rational. The Lean proof below
argues through the cocenter `G/D` and uses the Library's results on group schemes and fppf
quotients.

## Proof

Let `q : G → Q` be the fppf quotient of `G` by its derived group: `Q` is a torus and the kernel
of `q` is `D` (`cocenterQuotientExistence`). Since `G` is quasi-split, it has a geometric Borel
subgroup `B` defined over `F` (`IsQuasiSplit.exists_isGeometricBorelSubgroup`), and `B` contains
a maximal torus `T` of `G` defined over `F`
(`StarActionQuasiSplit.exists_isMaximalTorus_comp_of_isGeometricBorel`). Write `j : T → G` for
the inclusion. The proof has five steps.

1. `isInducedTorus_derivedIntersection`: the torus `T ∩ D` is induced. The theorem
   `normalSubgroupIntersection` gives a geometric Borel subgroup `B ∩ D` of `D`. The theorem
   `isMaximalTorus_commutativeSubgroupIntersectionSnd_derived` shows that `T ∩ D` is a
   maximal torus of `D`, and it lies in `B ∩ D` because `T` lies in `B`. The factorization is
   built with `SubgroupFunctor.IsRepresentedBy.factorHom`. Since `D` is simply connected, the
   maximal torus of a Borel pair of `D` defined over `F` is induced
   (`isInducedTorus_of_borelMaximalTorus`).
2. `isFppfQuotient_torus_cocenter`: the composite `j ≫ q : T → Q` is the fppf quotient of `T`
   by `T ∩ D`. It is surjective because the product map `T × D → G` is surjective
   (`derivedMaximalTorusProductSurjectivity`). It is then flat, because it is a dominant
   homomorphism onto a reduced group (`DominantHom.flat_surjective`). Its kernel is the
   preimage in `T` of the kernel `D` of `q`.
3. `torus_cocenter_points_surjective`: `T(F) → Q(F)` is surjective. A quotient of a torus by
   an induced torus is surjective on rational points (`inducedTorusQuotientPointSurjectivity`,
   applied with base field and extension both equal to `F`). Steps 1 and 2 supply its
   hypotheses.
4. `affinePointsTarget_mem_fixedSubgroup`: the image `q(y) ∈ Q(F̄)` is fixed by `Gal(F̄/F)`.
   For each `σ`, `σ(y)` is conjugate to `y`, and `Q` is commutative, so `σ(q(y)) = q(σ(y)) =
   q(y)`. This step does not use that `F` is a number field.
5. `exists_torus_mul_kernel`: a Galois-fixed point of the affine group `Q` over `F̄` comes from
   a rational point `s ∈ Q(F)` (`GaloisPoint.mem_range_extend_iff_algebraic`). By step 3,
   `s = q(t)` for some `t ∈ T(F)`. Then `q(t⁻¹ y) = 1`, so `t⁻¹ y` lies in the kernel of `q`
   over `F̄`. That kernel is the image of `D(F̄)` (`baseChangeBasePointsEquiv_mem_range`), so
   `t⁻¹ y = x` for some `x ∈ D(F̄)`, and `y = t · x`.

The theorem `borelTorusCosetLift` puts the five steps together for the Borel pair `(B, T)`
chosen above.

## Axioms

`borelTorusCosetLift` depends only on `propext`, `Classical.choice` and `Quot.sound`.
