# Bernstein–Lapid Theorem 2.3 on finite central coverings of adelic groups

The module `Langlands.Covering.CentralCoverEisensteinStatements` states, as proposition
definitions, the meromorphic continuation of Eisenstein series, the meromorphic continuation
of intertwining operators, the functional equation and the root-hyperplane singularities
(Bernstein–Lapid, Theorem 2.3 (1), (3), (4), (6), number field case) for automorphic
functions on a finite central covering of `G(𝔸)`. It supplies no proof. All declarations
are in the namespace `Langlands.Covering.CentralCover`:

- `CoverEisensteinMeromorphicContinuationStatement` (Theorem 2.3 (1), in the Fréchet form
  of the Corollary of §8.6);
- `CoverIntertwiningMeromorphicContinuationStatement` (Theorem 2.3 (3));
- `CoverEisensteinFunctionalEquationStatement` (Theorem 2.3 (4));
- `CoverIntertwiningRootHyperplaneStatement` and `CoverEisensteinRootHyperplaneStatement`
  (Theorem 2.3 (6), local form of the Corollary of §8.6), with their conjunction
  `CoverRootHyperplaneSingularitiesStatement`;
- `CoverEisensteinTheoremStatement`, the conjunction of the four.

Theorem 2.3 (2) of the source is the function field analogue of (1). The continuation of
intertwining operators is (3) in the printed numbering.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
  J. Amer. Math. Soc. 37 (2024), registered as
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein`: Theorem 2.3 (1), (3), (4), (6),
  journal p.191 (PDF page 5); §2.1–2.2, pp.190–191; the Corollary at the end of §8.6,
  p.226 (PDF page 40), and the proof of (6) in §8.6, pp.225–226; §3.1, p.192 (meromorphic
  functions with values in a locally convex space). The paper treats linear groups.
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge
  University Press, 1995: I.1.1, printed p.2, and I.1.3 (1), (3), printed pp.3–4
  (registered as `moeglin-waldspurger-1995-hypotheses-notation`), the finite central
  coverings and their lifts; II.1.5–II.1.6, printed pp.85–88 (registered as
  `moeglin-waldspurger-1995-eisenstein-definitions`), Eisenstein series and intertwining
  operators on such coverings. MW develop the theory of Eisenstein series in this
  generality throughout the book.

## Choice of setting: a common setting containing the linear groups

The statements are formulated in one setting that contains both the linear adelic groups
and their finite central coverings: Mœglin–Waldspurger's finite central coverings
`π : E → G(𝔸)` (I.1.1), over the group-scheme data of the linear statements of
`Langlands.Global` (the group scheme `G`, the parabolic data `p`, `iU`, `l`, `a`, `r`, the
compact subgroup `K`, the representation `rho`, the smooth structure `hsmooth`, `hcalc`).
The linear group is the identity covering `π = MonoidHom.id (AdelicGroupPoints F G)` with the
subtype lifts. This is the setting chosen rather than a separate port of the linear statements
to coverings, for the following reasons.

- **The cost is the same.** The linear proof `Langlands.Global.eisensteinMeromorphicContinuation`
  (module `Langlands.Global.AdelicEisensteinContinuationProof`) works with functions on the
  actual adelic points `G(𝔸)`: the Fréchet spaces, the analytic system, the local finiteness
  and the domination estimates are built on `AdelicGroupPoints F G` (694 of the 11,571
  modules in its import closure mention `AdelicGroupPoints`). Neither a port nor a common
  setting can reuse that chain without restating it for functions on `E`. Proving the
  continuation in the common setting therefore costs what porting the chain costs, together
  with a comparison of the definitions for the identity covering. That comparison is small
  next to the chain.
- **The linear statements are instances.** Each statement here keeps the binders and
  hypotheses of the linear statement of the same name (`EisensteinMeromorphicContinuationStatement`,
  `IntertwiningMeromorphicContinuationStatement`, `EisensteinFunctionalEquationStatement`,
  `IntertwiningRootHyperplaneStatement`, `EisensteinRootHyperplaneStatement`) and adds the
  covering `E`, `π`, the lift `σ` of `G(F)` and the lifts of the adelic unipotent radicals,
  with the hypotheses `IsFiniteCentralCovering π`, `IsRationalLift π σ` and
  `IsUnipotentLift`. For the identity covering the Eisenstein series, the intertwining
  operator and the parabolic subgroup are the linear ones (`eisensteinSeries_id`,
  `intertwiningOperator_id`, `parabolicCoverSubgroup_subtype` in
  `Langlands.Covering.CentralCoverEisensteinSeries`). The automorphy conditions and the
  Fréchet spaces on the covering are written with archimedean slices at every point
  instead of the global slices of the linear definitions, so for the identity covering they
  express the linear conditions in a different form (see the Markdown of
  `Langlands.Covering.CentralCoverAutomorphicForms`).
- **Coverings need their own definitions in any case.** On a covering there is no product
  decomposition into an archimedean and a finite part and no manifold structure, so even a
  port would have to define smoothness, `𝔷`-finiteness and the Fréchet spaces through
  slices, as the common setting does.

## Shared hypotheses

Every statement quantifies, after the group-scheme data of its linear counterpart, over a
type `E` with `Group E`, `TopologicalSpace E`, `IsTopologicalGroup E`, homomorphisms
`π : E →* AdelicGroupPoints F G`, `σ : rationalSubgroup F G →* E` and lifts
`jU : parabolicUnipotentImage F p iU →* E` (and `jV : parabolicUnipotentImage F q iV →* E`
when a second parabolic `Q = M'V` occurs), and assumes

- `IsFiniteCentralCovering π` (MW I.1.1),
- `IsRationalLift π σ` (MW I.1.3 (1)),
- `IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU`, and the same for `jV`
  (MW I.1.3 (3)).

The inducing function `φ : E → ℂ` is an automorphic function on
`parabolicCoverSubgroup σ iU l jU \ E` = `ι_U(U(𝔸)) σ(M(F)) \ E` for the archimedean part
`K.comap (ofInfinite F G)` of `K` (`IsCoverAutomorphicFunctionOn`). The universe of `E` is a
second universe parameter `v` of every statement.

## The statements

1. `CoverEisensteinMeromorphicContinuationStatement`. There is `E' : X^*(P) ⊗ ℂ → (E → ℂ)`
   such that (a) for some `R₀`, `E'(λ) = eisensteinSeries hK π σ φ λ` whenever
   `r.IsRegularParameter hA hT R₀ λ` (the region `⟨Re λ, α^∨⟩ ≫ 0`, as in the linear
   statement); (b) for every linear coordinate system `e : ℂⁿ ≃ X^*(P) ⊗ ℂ` and every
   `s₀` there are an open neighbourhood `W` of `s₀`, a real `R`, a finite-level subgroup `L`
   of `E` (`IsFiniteLevelSubgroup π L`), a function
   `f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L` and `D ⊆ W` with
   `IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D`, and for every `s ∈ D` the underlying function of
   `f s` is `E'(e s)`, an automorphic function on `σ(G(F)) \ E`
   (`IsCoverAutomorphicFunctionOn … σ.range …`). As in the linear statement, the local
   Fréchet formulation is that of the Corollary of §8.6, and the weight is a power of the
   adelic norm of `rho`, read through `π`.
2. `CoverIntertwiningMeromorphicContinuationStatement`. There are finitely many automorphic
   functions `ψ i` on `ι_V(V(𝔸)) σ(M'(F)) \ E` and functions `coeff i` on `X^*(P) ⊗ ℂ`,
   meromorphic in linear coordinates (`IsMeromorphicInCoordinatesOn`) with one domain `D`,
   such that `intertwiningOperator hK hK' π σ iU l iV jV c π' w φ λ = ∑ i, coeff i λ • ψ i`
   for `Re λ` sufficiently regular. As in the linear statement, the values lie in one
   finite-dimensional space of automorphic functions.
3. `CoverEisensteinFunctionalEquationStatement`. For any `EP` continuing `E(φ, λ)`, any
   `ψ i`, `coeff i` as in 2 and any `EQ i` continuing `E(ψ i, μ)` (each meromorphic at
   every point of `E` with one domain), `EP λ g = ∑ i, coeff i λ * EQ i (wλ) g` for
   `λ ∈ DP ∩ D` with `wλ ∈ DQ`, where `wλ = weylParameter l c π' λ`. This is
   `E(M(w, λ)φ, wλ) = E(φ, λ)`.
4. `CoverIntertwiningRootHyperplaneStatement` and `CoverEisensteinRootHyperplaneStatement`.
   Near every `λ₀ = e s₀` there are a finite set `S` of roots of `A` in the unipotent
   radical of `P`, an exponent `m` and an open neighbourhood `W` of `s₀` such that for every
   `g ∈ E` the function `λ ↦ (∏_{β ∈ S} B(λ - λ₀, β))^m · F(λ)(g)` agrees on the domain
   with a function holomorphic on `W`, for `F = ∑ i, coeff i • ψ i` (a continuation of
   `M(w, λ)φ`) and for `F = EP` (a continuation of `E(φ, λ)`). Since `S` and `m` do not
   depend on `g`, the singularities near `λ₀` lie on finitely many root hyperplanes
   through `λ₀`. As `λ₀` varies, the hyperplanes form a locally finite family: this is the
   local form of Theorem 2.3 (6) in §8.6.

The hypotheses on the continuations in 3 and 4 are meromorphy and agreement with the
series or the integral; no continuation, functional equation or singularity is assumed.

## Correspondence with the source

- Bernstein–Lapid treat linear groups. Their proof uses reduction theory, the
  Fréchet spaces of uniform moderate growth, constant terms along parabolic subgroups and
  the theory of analytic systems; Mœglin–Waldspurger (I.1.1, I.1.3) carry these through on
  finite central coverings, using the lifts of `G(F)` and of `U(𝔸)` and reading heights
  through `π`. The statements here are the results of Theorem 2.3 in that setting.
- The Eisenstein series and the intertwining operators are the actual sum and integral of
  `Langlands.Covering.CentralCoverEisensteinSeries`.
- Genuine automorphic functions (`IsGenuine`) for a character of the kernel are a special
  case of the automorphic functions assumed here.
- The relation of the Fréchet spaces with weight `‖g‖^R` to BL's spaces, the region of
  regular parameters and the role of the compact subgroup `K` are as in the Markdown of the
  linear statements.
