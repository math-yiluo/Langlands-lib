# Convergence of Shahidi's p-adic intertwining integral

This module proves `Langlands.PadicField.TopologicalData.ShahidiIntertwiningConvergenceStatement`
(module `Langlands.Representation.Shahidi.IntertwiningStatements`) for every prime `p`, every
`F : PadicField p`, every realization `T : F.TopologicalData` and all positive ranks `m`, `n`,
with the statement's universe levels left general. The theorem is
`Langlands.PadicField.TopologicalData.shahidiIntertwiningConvergence`.

## Sources

- F. Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for
  GL(n)*, American Journal of Mathematics 106 (1984), 67–111, printed page 72 (literature
  source `shahidi-1984-fourier`). For irreducible admissible `π₁` of `GL_m(F)` and `π₂` of
  `GL_n(F)`, the integral (0.1) `A(s, π, w_{m,n}) f(g) = ∫_{U'} f(w_{m,n} u' g) du'` converges
  for `Re(s) ≫ 0`. The source gives no proof there and refers to its references [15, 19, 22].
- J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après
  Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), 235–333 (literature source
  `waldspurger-2003-plancherel`), §IV.1, printed pp. 276–278, Théorème IV.1.1 (p. 278): for
  a representation `π` of finite length of the Levi subgroup `M`, there is `R ∈ ℝ` such that
  the standard intertwining integral `∫_{U∩U'\U'} f(u' g) du'` defining `J_{P'|P}(π ⊗ χ)`
  converges whenever `⟨Re(χ), α⟩ > R` for every `α ∈ Σ(P) ∩ Σ(P̄')`. This is the convergence
  result the proof uses, in the form the Library proves for block inductions of `GL_N`
  (below).

## What the proof uses

- `Langlands.NormalizedIntertwining.Unnormalized.exists_unnormalizedPresentation_positive`
  (module `UnnormalizedPositiveRank`): for the canonical realization of `F`, a block shape of
  positive total rank, a permutation `σ` of the blocks, irreducible admissible blocks `π` and
  any additive Haar measure on `F`, there are a rational family `P` and a real `c` such that,
  whenever `Re(s_i − s_j) > c` for every inversion `(i, j)` of `σ`, the standard intertwining
  integral of `I(π, s)` exists on every vector with value `P.value s`
  (`IsUnnormalizedPresentation`). This is the Library's form of Waldspurger's Théorème IV.1.1
  for `GL_N`.
- `Langlands.NormalizedIntertwining.intertwiningIntegral_twoBlocks` (module
  `CocycleAdjacentTwoBlock`): for the two-block shape `twoBlocks m n` and the transposition
  of its blocks, with central characters `ω₀`, `ω₁` of the blocks along the scalars, the
  standard integral for the transposition turns into a weak integral of Shahidi's integrand
  `a ↦ f(w_{m,n} u'(a) g)` against `rectangularMeasure ν n m`, tested by the smooth dual of
  the twisted inducing representation `embeddedInducing T B π s` of the block-diagonal Levi
  subgroup. Its value is `(ω₀(−1)^n)⁻¹` times the value at `g` of the intertwined function,
  reindexed to the source blocks; the factor comes from the signs of the Library's Weyl
  representative.
- `Langlands.NormalizedIntertwining.balancedShahidiSourceEquiv` and
  `balancedShahidiSourceTensorEquiv` (module `CocycleShahidiSource`): on the balanced
  parameter `balancedTwoBlockParameter z = (z/2, −z/2)`, the normalized two-block induction
  `I(π, (z/2, −z/2))` is equivalent to Shahidi's `I(z, π₁ ⊗ π₂)` (`shahidiSource`), and the
  values correspond under the coefficient equivalence `E`, which sends the pure tensor of
  `(v₀, v₁)` to `pairTensor v₀ v₁` (`balancedShahidiSourceEquiv_eval`,
  `balancedShahidiSourceTensorEquiv_tprod`).
- `Langlands.admissibleSchur_centralCharacter` (module `Smooth.Schur.Proof`): an irreducible
  admissible representation has a central character; composed with
  `GeneralLinear.scalarToCenter` it gives the characters `ω₀`, `ω₁` along the scalars.
- `Langlands.PadicField.TopologicalData.eq_canonicalTopologicalData` (module
  `Global.Factors.GLPoleRegionTransport`): every realization of a p-adic field is its
  canonical realization.

## A transfer lemma for weak integrals

`Langlands.HarmonicAnalysis.SmoothWeakIntegral.HasIntegral.map_of_openSubgroup`: let
`ρ` be a representation of `H` on `V`, `σ` a representation of `G` on `W`, `φ : H →* G` a
continuous homomorphism, `A : V →ₗ[ℂ] W` linear, and `H₀` an open subgroup of `H` on which
`A (ρ h x) = σ (φ h) (A x)`. If `f` has weak integral `v` tested by the smooth dual of `ρ`,
then `A ∘ f` has weak integral `A v` tested by the smooth dual of `σ`. Proof: a functional
`ℓ` of `W` fixed under `σ` by an open subgroup `K` of `G` gives the functional `ℓ ∘ A` of
`V`, fixed under `ρ` by the open subgroup `H₀ ⊓ φ⁻¹(K)`, so it is smooth; the hypothesis on
`f` applied to it is the claim for `ℓ`.

## The proof

1. The realization is replaced by the canonical one (`eq_canonicalTopologicalData`), and
   `n` is written as `k + 1`, so the total rank `m + (k + 1)` is a successor, as
   `exists_unnormalizedPresentation_positive` requires.
2. The given `π₁`, `π₂` are bundled as smooth representations (admissibility includes
   smoothness) and form the two blocks `twoBlockFactors` of `twoBlocks m n`. Simplicity of
   `π₁.asModule` and `π₂.asModule` gives irreducibility (`Representation.irreducible_iff_isSimpleModule_asModule`),
   so the blocks are irreducible admissible, and both have central characters.
3. `exists_unnormalizedPresentation_positive`, for the transposition `swap 0 1` and the
   measure `ν`, gives `c`. The transposition of two blocks has the single inversion `(0, 1)`,
   and at `s = (z/2, −z/2)` its condition reads `c < Re(z/2 − (−z/2)) = Re z`. The constant
   of the statement is `a = c`.
4. Let `Re z > c` and `f ∈ I(z, π₁ ⊗ π₂)`. Write `f` as the image of some
   `f' ∈ I(π, (z/2, −z/2))` under `balancedShahidiSourceEquiv`. Membership in
   `shahidiSourceDomain` asks, at each `g`, for a weak integral of
   `a ↦ f(w_{m,n} u'(a) g)` tested by the smooth dual of `pairRepresentation π₁ π₂`, the
   untwisted `π₁ ⊗ π₂` of `GL_m(F) × GL_n(F)`. Since `f(x) = E (f'(x))` for all `x`, this
   integrand is `E` applied to Shahidi's integrand of `f'`, and `intertwiningIntegral_twoBlocks`
   gives the weak integral of the latter tested by the smooth dual of `embeddedInducing`.
5. The transfer lemma is applied with `H` the block-diagonal Levi subgroup, `G` the product
   `GL_m(F) × GL_n(F)`, `φ` the inverse of the continuous isomorphism `leviEquivContinuous`,
   `A = E`, and `H₀` the open subgroup of the `h` whose blocks lie in the kernels of
   `|det|^{z/2}` and `|det|^{−z/2}` (open by `isOpen_ker_determinantComplexPower`). On `H₀`
   the twists of the blocks are trivial, so on a pure tensor both `E ∘ ρ(h)` and
   `σ(φ h) ∘ E` give `pairTensor (π₁(h₀) v₀) (π₂(h₁) v₁)` (`FiniteTensor.external_tprod`,
   `Shahidi.blockTensor_pairTensor`); pure tensors span, so the two linear maps agree.
   The value of the integral at `g` is `E` of the vector given by
   `intertwiningIntegral_twoBlocks`.

The proof of the main theorem raises `maxHeartbeats` to 1000000 for elaboration.

No convergence estimate is proved here: all analysis is in the Library's convergence theorem
`exists_unnormalizedPresentation_positive` for the standard intertwining integrals of block
inductions of `GL_N`. The Haar measure `ν` is
arbitrary, as in the statement, and no additional hypothesis is used.
