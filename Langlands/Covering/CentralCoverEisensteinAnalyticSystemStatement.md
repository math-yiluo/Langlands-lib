# The analytic system characterizing Eisenstein series on a covering

Module `Langlands.Covering.CentralCoverEisensteinAnalyticSystemStatement`
states `Langlands.Covering.CentralCover.CoverEisensteinAnalyticSystemStatement`
as a proposition definition. It supplies no proof.

It is the statement `Langlands.Global.EisensteinAnalyticSystemStatement`
(module `Langlands.Global.AdelicEisensteinAnalyticSystemStatement`) for
automorphic functions on a finite central covering `π : E → G(𝔸)`. With the
principle of meromorphic continuation (Bernstein–Lapid Theorem 3.3,
`MeromorphicContinuationHolomorphicStatement`) it implies the meromorphic
continuation of Eisenstein series on the covering,
`CoverEisensteinMeromorphicContinuationStatement` (module
`Langlands.Covering.CentralCoverEisensteinStatements`). That implication is
`coverEisensteinMeromorphicContinuation_of_analyticSystem` in
`Langlands.Covering.CentralCoverEisensteinContinuationReduction`.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein
  series*, J. Amer. Math. Soc. 37 (2024), registered as
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein` (journal page =
  PDF page + 186):
  - §8.4, the system `Ξ_fnl(λ)` and its Proposition, journal pp.223–224. The
    system is holomorphic and locally of finite type, and in the region
    `⟨Re λ, α^∨⟩ ≫ 0` (`α ∈ Δ_P`) its unique solution is `E(φ, λ)`. The
    second paragraph of the proof shows, through Lemma 8.1, that every
    solution at every parameter is an automorphic form.
  - §8.1, Lemma 8.1 ("Characterization of automorphic forms"), journal
    pp.221–222.
  - §8.6, the Corollary at its end, journal p.226: over every bounded open set
    of parameters the proof works in one Fréchet space `𝔉^R`.
  - §3.3, analytic systems of linear equations, journal pp.193–194.
  The paper treats linear groups.
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein
  Series*, Cambridge University Press, 1995: I.1.1 and I.1.3 (registered as
  `moeglin-waldspurger-1995-hypotheses-notation`), finite central coverings
  and their lifts; II.1.5 (registered as
  `moeglin-waldspurger-1995-eisenstein-definitions`), Eisenstein series on
  such coverings.

## Setting

The binders, in order, are those of
`CoverEisensteinMeromorphicContinuationStatement`:

- the group-scheme data of the linear statement: a connected reductive `G`
  over a number field `F`, a parabolic `p : P → G` with geometric unipotent
  radical `iU`, rational Levi `l` and split component `a`, presented by
  `r : ParabolicRootPresentation p l a`;
- a finite central covering `π : E → G(𝔸)` (`IsFiniteCentralCovering π`), a
  lift `σ` of `G(F)` (`IsRationalLift π σ`) and a lift `jU` of `U(𝔸)`
  (`IsUnipotentLift`), where `E : Type v` is a topological group;
- a maximal compact subgroup `K` with `P(𝔸)K = G(𝔸)` (`hK`), a closed matrix
  embedding `rho` of size `N > 0`, and the smooth-structure data `hsmooth`,
  `hcalc`;
- `φ : E → ℂ`, an automorphic function on `ι_U(U(𝔸)) σ(M(F)) \ E`:
  `IsCoverAutomorphicFunctionOn` for `parabolicCoverSubgroup σ iU l jU` and
  the archimedean part of `K`.

## Conclusion

There is a real `R₀` with the following property. Let `e : ℂⁿ ≃ₗ[ℂ] X^*(P) ⊗ ℂ`
be a linear coordinate system and `W ⊆ ℂⁿ` a bounded open set. Then there are:

- a real `R` and a subgroup `L` of `E` with `IsFiniteLevelSubgroup π L`;
- an index type `Idx : Type v`;
- for each `i ∈ Idx`, continuous linear forms `eqn i s : 𝔉^R_L → ℂ` and
  scalars `c i s`, parametrized by `s ∈ W`.

Here `𝔉^R_L` is `UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L`:
left `σ(G(F))`-invariant, continuous, right `L`-invariant functions on `E`
whose derivatives all have growth exponent `R`. The system at `s` is
`eqn i s v = c i s` for all `i`, with solution set `systemSolutions eqn c s`.
They satisfy:

1. `IsAnalyticSystem 𝓘(ℂ, Fin n → ℂ) eqn c`: every `s ↦ eqn i s v` and every
   `c i` is holomorphic on `W`.
2. `IsLocallyFiniteType 𝓘(ℂ, Fin n → ℂ) (systemSolutions eqn c)`.
3. At every `s ∈ W` with `e s` `R₀`-regular
   (`r.IsRegularParameter hA hT R₀ (e s)`), the system has exactly one
   solution `v`. Its underlying function on `E` is the Eisenstein series
   `eisensteinSeries hK π σ φ (e s)` (module
   `Langlands.Covering.CentralCoverEisensteinSeries`).
4. At every `s ∈ W`, every solution is an automorphic function on
   `σ(G(F)) \ E`: `IsCoverAutomorphicFunctionOn` for `σ.range` and the
   archimedean part of `K`.

## Correspondence with the source

The statement is the linear statement with the covering data added, and
with each object on `G(𝔸)` replaced by its analogue on `E`. The page of
`Langlands.Global.AdelicEisensteinAnalyticSystemStatement` explains the
formulation choices, which are unchanged:

- bounded parameter sets in linear coordinates and one Fréchet space `𝔉^R_L`
  over each (Corollary of §8.6);
- scalar equations, obtained by composing the source's vector-valued
  equations with continuous linear forms;
- one regularity constant `R₀`, chosen before the coordinates and the set;
- automorphy of all solutions (the step through Lemma 8.1).

Changes for the covering:

- **The level `L`.** On the covering, `L` is a finite-level subgroup of `E`
  (`IsFiniteLevelSubgroup π L`). It lies over `G(𝔸_f)` and contains a
  neighbourhood of `1` in the preimage of `G(𝔸_f)`. This is the analogue of
  an open subgroup of `G(𝔸_f)`. `φ` is right invariant under such a subgroup
  (`IsSmoothFunction`), and so are the Eisenstein series and the functions the
  equations produce.
- **Universe of the index type.** `Idx` lives in the universe of `E`, the
  universe of the Fréchet space, as in the linear statement where both live in
  the universe of `F`.

## Provenance

Derived. Bernstein–Lapid prove the Proposition of §8.4 for linear groups. The
covering version is the same proposition for the automorphic functions on a
finite central covering defined in
`Langlands.Covering.CentralCoverAutomorphicForms`, following
Mœglin–Waldspurger's treatment of Eisenstein series on such coverings. It is
the intermediate statement of the covering analogue of the Bernstein–Lapid
proof of Theorem 2.3 (1).
