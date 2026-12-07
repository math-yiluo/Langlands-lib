# Meromorphic continuation of Eisenstein series on a covering from an analytic system

Module `Langlands.Covering.CentralCoverEisensteinContinuationReduction` proves
the conditional theorem

```
coverEisensteinMeromorphicContinuation_of_analyticSystem :
  MeromorphicContinuationHolomorphicStatement.{0, 0, v, v, 0} →
  CoverEisensteinAnalyticSystemStatement.{u, v} →
  CoverEisensteinMeromorphicContinuationStatement.{u, v}
```

in the namespace `Langlands.Covering.CentralCover`. The first premise is the
holomorphic part of the principle of meromorphic continuation
(Bernstein–Lapid Theorem 3.3, module
`Langlands.Analysis.Meromorphic.ContinuationPrincipleStatement`). The second
is the analytic system characterizing Eisenstein series on a finite central
covering (module
`Langlands.Covering.CentralCoverEisensteinAnalyticSystemStatement`). The
conclusion is Bernstein–Lapid Theorem 2.3 (1) on the covering, in the Fréchet
form of the Corollary of §8.6 (module
`Langlands.Covering.CentralCoverEisensteinStatements`). Both premises are
explicit hypotheses. Nothing is asserted unconditionally.

The universe levels of the principle are those of this application: the
parameter space `ℂⁿ` and its open sets are in `Type`; the Fréchet spaces on
the covering and the index type of the equations are in `Type v`, the
universe of `E`; the equations take values in `ℂ`.

## Auxiliary results

- `finiteAdelicPreimage π`: the subgroup of points `y` of `E` with
  archimedean component of `π y` equal to `1`, the preimage of `G(𝔸_f)`.
  `isFiniteLevelSubgroup_finiteAdelicPreimage` proves that it is a
  finite-level subgroup (the whole of `E` is the required neighbourhood).
- `zero_isCoverAutomorphicFunctionOn`: if `π` is a covering map, the zero
  function on `E` is an automorphic function on `Γ \ E` for every `Γ` and
  every `Kinf`. Left invariance, continuity, finiteness under `Kinf` and
  moderate growth are immediate. The zero function on `G(F∞)` is a slice at
  every point. It is right invariant under `finiteAdelicPreimage π`. For
  `𝔷`-finiteness take the unit ideal. Every slice `h` of the zero function
  gives the same derivatives at `1` as the zero slice
  (`plotSmoothEnvelopingAction_slice_eq`, module
  `Langlands.Covering.CentralCoverSliceLocality`), so `(z h)(1) = 0`. The
  covering-map hypothesis is used only here.

## Proof of the reduction

The proof is that of `eisensteinMeromorphicContinuation_of_analyticSystem`
(module `Langlands.Global.AdelicEisensteinContinuationReduction`), with the
objects on `G(𝔸)` replaced by those on `E`. It reuses that module's gluing
results `gluedContinuation`, `gluedContinuation_eq`,
`gluedContinuation_of_mem`, and its lemmas `connectedSpace_of_convex`,
`isMeromorphicOn_zero`, `exists_meromorphic_unique_solution` and
`isOpen_setOf_isRegularParameter`. Let `R₀` be the constant of the analytic
system.

1. If `X^*(P) ⊗ ℂ` has no linear coordinate system `ℂⁿ ≃ X^*(P) ⊗ ℂ`, take
   `E'` to be the Eisenstein series. The second clause is vacuous.
2. If no parameter is `R₀`-regular, take `E' = 0`. Near every point, on the
   unit ball, take `R = 0`, `L = finiteAdelicPreimage π`, the zero function
   into `𝔉^0_L` and the whole ball as domain of holomorphy
   (`isMeromorphicOn_zero`). The values are automorphic by
   `zero_isCoverAutomorphicFunctionOn`.
3. Otherwise fix an `R₀`-regular anchor ball `A` in coordinates. The
   regularity condition is open in coordinates
   (`isOpen_setOf_isRegularParameter`). Define `E'` as the glued continuation
   over the spaces `𝔉^R_L` with `(R, L)` ranging over `ℝ × Subgroup E`. The
   evaluation forms are `UniformGrowthFrechetSpace.evalCLM`. Given
   coordinates `e` and a point `s₀`, choose a ball `B` containing `s₀` and the
   coordinates of `A`. The analytic system on `B` gives `R`, `L` and the
   equations. With the local instances
   `UniformGrowthFrechetSpace.isTopologicalAddGroup`, `continuousSMul` and
   `locallyConvexSpace` (module
   `Langlands.Covering.CentralCoverUniformGrowthFrechetInstances`, each
   needing that `π` is a covering map) and the instance `T2Space`, the
   principle of meromorphic continuation applies on `B`. It gives a
   meromorphic `v : B → 𝔉^R_L` whose values are the unique solutions on its
   domain of holomorphy. These are the Eisenstein series at regular
   parameters, so `E'` agrees with the underlying functions of `v`
   (`gluedContinuation_eq`). The values are automorphic because all solutions
   are.

## Provenance

Derived. This is the step "Theorem 3.3 applied to the system of §8.4" by which
Bernstein–Lapid deduce Theorem 2.3 (1) and the Corollary of §8.6 (registered
as `bernstein-lapid-2024-meromorphic-continuation-eisenstein`, §8.4 and the
end of §8.6, journal pp.223–226). Here it is carried out for functions on a
finite central covering, through the same gluing over bounded sets of
coordinates as in the linear module.
