# Traces through a density on `K`; infinitesimal characters of irreducible modules

Module: `Langlands.Representation.RealReductive.CasimirMultiplierTrace`, namespace
`Langlands.RealReductive`.

This internal module gathers what is needed to turn clause (M1) of
`KFiniteMultiplierStatement` into a statement about traces. It also gathers two standard
facts about irreducible Harish-Chandra modules.

## Linearity of integrated operators and traces

For a representation `π` of `G'` on a Banach space, a subgroup `H` and a measure `μ` on `H`:

- `HasIntegratedOperator.add`, `HasIntegratedOperator.const_smul`: if `T` and `T'` are the
  integrated operators of `f` and `f'`, then `T + T'` is that of `f + f'` and `a • T` that of
  `a • f`.
- `HasTraceOn.add`, `HasTraceOn.const_smul`, `HasTraceOn.sum`: the same for traces, so,
  together with `hasTraceOn_zero` from `IndexFunctionFromRegularizedMeasureProof`,
  `HasTraceOn π H μ f c` is linear in the pair `(f, c)`. This covers finite sums over a
  `Finset` too.

## Densities on `K`

- `RealReductiveGroup.SmoothKAutomorphism.transport_refl`: transport along the identity
  automorphism of `G` is the identity.
- `RealReductiveGroup.densityOperator_mem_kFiniteDistributionAlgebra hh`: for a `K`-finite
  density `h` (`IsKFiniteDensity`), the operator `R.densityOperator h` of `h dk` lies in
  `R.kFiniteDistributionAlgebra`. It is one of the generators of that algebra, taken with the
  identity automorphism and `u = 1`.

## From traces over `K` to traces over `G`

`hasTraceOn_top_of_densityOperator R V μ hf hfc hh t hM hc`: let `V` be a Hilbert
representation of `G` and `μ` a measure on `G` (the subgroup `⊤`) that is finite on compact
sets. Let `f` be continuous with compact support on `G`, and `h` a function on `G` whose
restriction to `K` is continuous. Suppose:

- `hM`: every integrated operator `T` of `f` maps each Harish-Chandra vector `x` to `t • y`,
  where `y` is the value of the distribution `h dk` at `x` (`IsDistributionActionValue`);
- `hc`: `π(h dk)` is trace class with trace `c` for the Haar probability measure of `K`.

Then `π(f)` is trace class with trace `t * c`.

Proof. Since `f` is continuous with compact support, the integrated operator `π(f)` exists
(`exists_hasIntegratedOperator`, module `BiKFiniteTrace`). By `hM`, `π(f)` agrees with
`t • π(h dk)` on the Harish-Chandra vectors, which are dense (`dense_harishChandraSpace`).
Both operators are continuous, so they are equal. Scalar multiples of trace-class operators
are trace class, and the trace is linear.

Hypothesis `hM` is exactly the first half of clause (M1) of `KFiniteMultiplierStatement`. Apply
(M1) to the element `⟨R.densityOperator h, _⟩` of the algebra of `K`-finite distributions,
with `t` the transform `H_α(χ(Ω))` of the multiplier at the infinitesimal character.

## Irreducible Harish-Chandra modules

Let `π` be a Fréchet representation admissible for `K` (`IsAdmissibleLC`), and `(ρ, dπ)` its
Harish-Chandra module (`IsHarishChandraModuleOf`), assumed irreducible (`IsIrreducibleGKModule`).

- `isAdmissibleGKModule_of_harishChandraSpace`: `ρ` is admissible as a `K`-module. A
  `K`-intertwiner from a finite-dimensional representation `τ` into `ρ` is, after composing with
  the inclusion of the Harish-Chandra vectors, a `K`-intertwiner into `π`. These spaces are
  finite-dimensional by admissibility, and the composition map is injective.
- `pairAdjoint_eq_complexAdjoint'`: the adjoint action of `K` in the Harish-Chandra pair is the
  restriction of the complexified adjoint action of `G`.
- `compact_mul_lift_eq`: `ρ(k) ∘ dπ(z) = dπ(Ad(k) z) ∘ ρ(k)` for `z ∈ U(𝔤_ℂ)`. It holds on
  generators by the compatibility of `ρ` and `dπ`, and the general case follows by induction on
  `z`.
- `exists_lift_eq_algebraMap_of_isIrreducible`: **Schur's lemma for central elements.** If `z`
  is in the centre of `U(𝔤_ℂ)` and fixed by `Ad(g)` for every `g ∈ G` (for instance a Casimir
  element), then `dπ(z)` is a scalar. By `compact_mul_lift_eq` the operator `dπ(z)` commutes
  with `K`; it commutes with `𝔤_ℂ` because `z` is central. Schur's lemma for admissible
  irreducible `(𝔤_ℂ, K)`-modules (`IsIrreducibleGKModule.exists_eq_algebraMap_of_commute`) then
  makes it a scalar.
- `exists_hasSpecifiedInfinitesimalCharacter_of_isIrreducible hR`: if `G` is of inner type
  (`IsInnerType`), every element of the centre is fixed by `Ad(G)` (`innerTypeEnvelopingCenter`).
  So the whole centre acts by scalars, and these scalars form an algebra character `χ` with
  `HasSpecifiedInfinitesimalCharacter R dπ χ`.
- `GKModule.hasFiniteLength_of_isIrreducible`: an irreducible `(𝔤_ℂ, K)`-module has finite
  length. Its lattice of stable subspaces has the two elements `⊥` and `⊤`, so it is finite,
  and both chain conditions hold.
