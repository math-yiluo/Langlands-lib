# Multiplicative `2`-cocycles and the cochain model

This file connects the multiplicative cocycle conventions of
`Langlands.Endoscopy.Rigid.GerbeStatement` (`IsTwoCocycle`, `IsTwoCoboundary`, `HasInvariant`)
with the locally constant cochain model `Langlands.ProfiniteCohomology.cochains`, and records
the module-theoretic facts about the finite levels `u_{E/F,n}(K)` (`LevelU`) of Kaletha,
*Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §3.1, that the
computation of `H²(Γ, u_{E/F,n})` in the proof of Theorem 3.1 uses. Everything here is standard
bookkeeping: the cocycle conventions agree with the inhomogeneous ones of
Neukirch–Schmidt–Wingberg I §2.

## Modules from multiplicative groups

- `mulRep A`: a commutative group `A` with a distributive action of `G`, written additively
  (carrier `Additive A`), as a representation of `G` over `ULift ℤ`; `mulRep_ρ_apply` computes
  the action. The units module is of this form: `unitsModule_eq_mulRep` holds by `rfl`.
- `isSmoothRep_mulRep_of_isLocallyConstant`: if every orbit map `σ ↦ σ • a` is locally
  constant, `mulRep A` is smooth (its stabilizers are the fibres of these maps).

## Cocycles

`G` is a topological group and `mulRep A` is smooth.

- `mem_cocycles₂_of_isTwoCocycle`: the multiplicative cocycle identity is the additive one of
  Mathlib's `groupCohomology.cocycles₂`.
- `cocycleOfFun c hc`: the cocycle of the cochain model given by a locally constant
  multiplicative `2`-cocycle `c` (through `cocyclesOfCocycles₂`); `cochainOf_cocycleOfFun`:
  its cochain is `v ↦ c(v 0, v 1)`.
- `isTwoCoboundary_iff`: `c` is the coboundary of a locally constant `1`-cochain exactly when
  the class of `cocycleOfFun c hc` vanishes (through `cohomologyπ_two_eq_zero_iff`).
- `isTwoCocycle_cochainOf`, `cocycleOfFun_cochainOf`: every cocycle of the model is
  `cocycleOfFun` of the multiplicative function of its cochain; together with
  `cohomologyπ_surjective` every class in `H²` is represented by an `IsTwoCocycle`.
- `IsTwoCocycle.map`, `IsTwoCoboundary.map`: push-forward along an equivariant homomorphism
  `χ : A →* B`.

## Units and invariants

- `isSmoothRep_mulRep_units`: for an algebraic extension `K/F`, `mulRep Kˣ` is smooth, being
  the units module (`isSmoothRep_unitsModule`).

For a Galois extension `K/F`:

- `hasInvariant_iff`: for a locally constant `2`-cocycle `f : Γ × Γ → Kˣ`, `HasInvariant inv f q`
  holds exactly when `inv` of the class of `cocycleOfFun f hf` is `q`.
- `IsLocalInvariant.map_zero`: a local invariant vanishes at `0` (the nonarchimedean invariant
  is an additive equivalence; the archimedean one is `0` at `0` by definition).
- `hasInvariant_zero_of_isTwoCoboundary`, `hasInvariant_one`: coboundaries, in particular the
  constant cocycle `1`, have invariant `0`.

## The finite levels

For a Galois extension `K/F` and a level `i = (N, n)`:

- `levelRep i`: `u_{E/F,n}(K)` as the representation `mulRep (LevelU i)`.
- `levelRAction_eq_self_of_mem`: an element of `N` fixing every value of `f ∈ R_{E/F}[n]` fixes
  `f` (it acts trivially on `Γ/N`, as `N` is normal).
- `isSmoothRep_levelRep`: the stabilizer of the class of `f` contains `N` intersected with the
  stabilizers (`unitOpenStabilizer`) of the finitely many values of `f`, an open subgroup.
- `finite_levelR`, `finite_levelU`, `finite_levelRep`: these modules are finite, since `f`
  takes values in the `n`-th roots of unity of `K` on the finite set `Γ/N`.
- `levelCharacter_smul`: the characters `a · N_{E/F}` (`levelCharacter`) are Galois
  equivariant, `levelCharacter i a ha (σ • x) = σ • levelCharacter i a ha x`, by reindexing the
  product over `Γ/N` along `x ↦ σ⁻¹ x`.
