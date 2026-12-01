# Finiteness of étale cohomology of proper schemes, from its constant case

`Langlands.Cohomology.ProperEtaleFinitenessStatement f R` (module
`Langlands.Cohomology.EtaleFiniteness.ProperStatement`) asserts, for a proper
morphism `f : X ⟶ Spec K` with `K` separably closed and a commutative ring
`R`, that every finite locally constant sheaf `T` of `R`-modules on the small
étale site of `X` has finite cohomology groups
`(EtaleDerivedSections.cohomology X R q).obj T`. It is the finite locally
constant case of SGA 4, Exposé XIV, Corollaire 1.2, without a condition prime
to the characteristic.

This module proves it from two inputs, which it takes as hypotheses:

- the comparison `Langlands.Cohomology.EtaleModuleAbelianCohomologyStatement
  X R` (module `Langlands.Cohomology.EtaleFiniteness.ModuleAbelianStatement`)
  between that cohomology and Mathlib's `Sheaf.H` of an abelian sheaf `G`
  valued in `AddCommGrpCat.{u + 1}` whose underlying presheaf is
  `T.obj ⋙ forget₂ ⋙ AddCommGrpCat.uliftFunctor`;
- finiteness of `Sheaf.H (Y.constantZMod ℓ) q` for every prime `ℓ` and every
  scheme `Y` proper over an algebraically closed field, in the two cases
  `Langlands.Cohomology.ProperConstantPrimeEtaleFinitenessStatement` (`ℓ`
  invertible in the field) and
  `Langlands.Cohomology.ProperConstantCharEtaleFinitenessStatement` (`ℓ` the
  characteristic), both in the module
  `Langlands.Cohomology.EtaleFiniteness.ConstantPrimeStatement`.

This file does not prove these inputs. Only the standard axioms `propext`,
`Classical.choice` and `Quot.sound` are used.

## The reduction for one morphism

`properEtaleFiniteness_of_comparison_of_constantZMod f R hcomp hconst` proves
`ProperEtaleFinitenessStatement f R`. The hypothesis `hcomp` is the body of
`EtaleModuleAbelianCohomologyStatement X R`, written out so that the
quasi-compactness and quasi-separatedness instances of `X` are not needed to
state it; `hconst` is finiteness of `Sheaf.H (Y.constantZMod ℓ) q` for all
algebraically closed `k : Type u`, all proper `Y ⟶ Spec k`, all primes `ℓ` and
all `q`.

Let `T` be finite locally constant and `q : ℕ`. `X` is quasi-compact because
`f` is proper.

1. `exists_isConstructibleSheaf_moduleLiftSheaf` (module
   `Langlands.Cohomology.EtaleFiniteness.ModuleSheafLift`) gives `N ≠ 0`, a
   constructible sheaf `C` of `ULift (ZMod N)`-modules and an isomorphism `eC`
   from the underlying abelian sheaf of `C` to `moduleLiftSheaf T`.
2. `moduleLiftSheaf T` has underlying presheaf
   `T.obj ⋙ forget₂ ⋙ AddCommGrpCat.uliftFunctor` by definition, so `hcomp`
   applies with `G := moduleLiftSheaf T` and the identity isomorphism and
   gives an additive equivalence `φ` from
   `(EtaleDerivedSections.cohomology X R q).obj T` to
   `Sheaf.H (moduleLiftSheaf T) q`.
3. For every scheme `Y` proper over `K` and every finite abelian group `A`,
   `Sheaf.H` of the constant sheaf with value `A` on `Y` is finite:
   `finite_H_constantZMod_of_isSepClosed` (module
   `Langlands.Cohomology.EtaleFiniteness.SepClosedConstant`) turns `hconst`
   into finiteness for `ℤ/ℓ` on schemes proper over `K`, and
   `finite_H_constantSheaf_of_finite_H_constantZMod` (module
   `Langlands.Cohomology.EtaleFiniteness.ConstructibleDevissage`) passes to
   all finite `A`.
4. `ULift (ZMod N)` is a finite ring, so
   `finite_H_sheafForget₂_of_isConstructibleSheaf` (same module) applied to
   `f` and `C`, with step 3 as hypothesis, shows that `Sheaf.H` of the
   underlying abelian sheaf of `C` is finite in degree `q`; by `eC` and
   `finite_H_of_iso`, so is `Sheaf.H (moduleLiftSheaf T) q`.
5. Through `φ`, the cohomology group of `T` is finite.

## Assembly from the statements

`finite_H_constantZMod_of_statements hprime hchar` derives `hconst` from the
two constant statements, each assumed for all algebraically closed `k`, all
proper `Y ⟶ Spec k` and all primes. For a prime `ℓ`, if `(ℓ : k) ≠ 0` the
first statement applies; otherwise `k` has characteristic `ℓ`
(`CharP.charP_iff_prime_eq_zero`) and the second applies.

`properEtaleFiniteness_of_statements hcomp hprime hchar f R` assumes the
comparison `EtaleModuleAbelianCohomologyStatement X R` for all quasi-compact
quasi-separated `X : Scheme.{u}` and all commutative `R : Type u`, together
with the two constant statements, and proves
`ProperEtaleFinitenessStatement f R` for every proper `f : X ⟶ Spec K` with
`K` separably closed. `X` is quasi-compact and quasi-separated because `f` is
proper, so the comparison applies to `X`, and the previous theorem concludes.
