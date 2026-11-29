# A supercuspidal test function at a split place

The module `Langlands.BaseChange.SplitSupercuspidalSelection` defines the proposition
`SplitSupercuspidalTestStatement.{u, uW}` and proves it (`splitSupercuspidalTest`). At a place
where a cyclic extension splits completely, the local algebra is `F^{l+1}` with the cyclic shift.
There the statement gives one test function that detects supercuspidal tensor factors through
twisted traces. The same function has σ-orbital integrals that vanish off the σ-elliptic set and
are nonzero on an open set of σ-elliptic elements. Every proof in the module is complete.

## Notation

- `F : Type u` is a nonarchimedean local field of characteristic zero. `n = r + 1`, and
  `GL_n(F)` (`GeneralLinear n F`) carries its Borel σ-algebra.
- `F^{l+1}` is `Fin (l + 1) → F`, with the cyclic shift `σ = splitCyclicShift F (l + 1)`,
  `(σ x) i = x (i + 1)` (module `Langlands.BaseChange.SplitPlace`). It is a cyclic `F`-algebra of
  order `l + 1` (`isCyclicAlgebra_splitCyclicShift`). `GL_n(F^{l+1})` carries its Borel σ-algebra
  and its topology from `F^{l+1}`. `splitGLCoordinates F n (l + 1)` (written `κ`) identifies it
  with `GL_n(F)^{l+1}` as a topological group, and `κ(g^σ)_i = κ(g)_{i+1}`.
- For `χ : Fin (l + 1) → C_c^∞(GL_n(F))`, the split tensor `χ₀ ⊗ ⋯ ⊗ χ_l` is
  `g ↦ ∏ᵢ χᵢ(κ(g)ᵢ)` (`splitTensor`, module `Langlands.BaseChange.CuspForm`). `splitTensorTest χ`
  is the same function as a Schwartz–Bruhat function (by `splitTensorCuspForm`).
- For representations `ρ₀, …, ρ_l` of `GL_n(F)` on spaces `V i`, the representation
  `Π = tensorPullbackRepresentation n (fun i => Pi.evalRingHom _ i) ρ` (module
  `Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorTraceStatement`) acts on
  `⨂ᵢ V i` by `g ↦ ⨂ᵢ ρᵢ(κ(g)ᵢ)`. It is `ρ₀ ⊗ ⋯ ⊗ ρ_l`, read on `GL_n(F^{l+1})` through the
  coordinate projections `F^{l+1} → F`.
- A `SigmaIntertwiner σ n Π` is an isomorphism `A` of `Π` onto `Π^σ : g ↦ Π(g^σ)`.
  `twistedDistribution μ Π hP A φ` is the twisted trace `tr(Π(φ) ∘ A)`, and `Hecke.integratedAction
  μ ρ _ f` is the operator `ρ(f) = ∫ f(g) ρ(g) dμ(g)`.
- `GeneralLinear.IsSupercuspidal ρ` (module `Langlands.Representation.Classification.Supercuspidal`)
  says that `ρ` is admissible and its Jacquet modules vanish for every proper block parabolic
  subgroup and all its conjugates. `HasVanishingConstantTerms φ` (module
  `Langlands.BaseChange.CuspForm`) says that the constant terms of `φ` along every proper standard
  block parabolic subgroup vanish.
- σ-regular, σ-elliptic, σ-centralizers `G^σ_δ`, σ-orbital integrals
  `sigmaOrbitalIntegral σ n δ νδ φ = ∫ φ(x⁻¹ δ x^σ) dνδ(x)`, compatible quotient measures
  (`IsCompatible`) and `SigmaOrbitalIntegralsVanishOffElliptic` are the Library notions of the
  modules `Langlands.BaseChange.Norm`, `Langlands.BaseChange.OrbitalIntegral` and
  `Langlands.BaseChange.EllipticOrbitalIntegral`.

## Statement

`SplitSupercuspidalTestStatement.{u, uW}` says the following. For every `F`, `r` and `l` as
above, there is a Schwartz–Bruhat function `φ` on `GL_n(F^{l+1})`, `n = r + 1`, such that:

1. `φ` has vanishing constant terms.
2. Let `ρ₀, …, ρ_l` be irreducible admissible representations of `GL_n(F)` on spaces in
   `Type uW`, with `Π` as above admissible. Let `A` be an isomorphism of `Π` onto `Π^σ` and `μ` a
   Haar measure on `GL_n(F^{l+1})`. If `tr(Π(φ) ∘ A) ≠ 0`, then every `ρᵢ` is supercuspidal.
3. For every Haar measure on `GL_n(F^{l+1})`, the σ-orbital integrals of `φ` vanish at every
   σ-regular element that is not σ-elliptic.
4. There is a nonempty open set `U ⊆ GL_n(F^{l+1})` of σ-elliptic elements with the following
   property. At every `δ ∈ U` the σ-orbital integral of `φ` is nonzero, for every Haar measure `μ`
   on `GL_n(F^{l+1})`, every right-invariant Haar measure `μδ` on `G^σ_δ` and every `νδ`
   compatible with `μ` and `μδ`.

In item 2 the factors `ρᵢ` need not be isomorphic to each other, and no central character is
fixed.

## The test function

`φ = f ⊗ e ⊗ ⋯ ⊗ e` (`splitTensorTest (Fin.cons f fun _ => e)`), where:

- `f = selectionTest ϖ ψ A₀` is the supercuspidal selection test of `GL_n(F)` (module
  `Langlands.Representation.AffineGeneric.SelectionTest`). Here `ϖ` is a uniformizer, `ψ` a
  nontrivial additive character of the residue field, and `A₀ ≠ 0` has nonzero Kloosterman sum.
- `e` is the normalized indicator `Hecke.HeckeAlgebra.normalizedIndicator μF K hK` of a compact
  open subgroup `K` under which `f` is bi-invariant (`Hecke.TestFunction.commonCompactOpenBiInvariance`),
  for the Haar measure `μF = Measure.haar` on `GL_n(F)`.

## Auxiliary results

Supercuspidality from the integrated action.

- `isSupercuspidal_of_integratedAction_affineGenericTest_ne_zero` and
  `isSupercuspidal_of_integratedAction_selectionTest_ne_zero`: an irreducible admissible
  representation `π` of `GL_{m+1}(F)` with `π(f) ≠ 0` is supercuspidal. This holds for `f` the test
  function `1_{I⁺} · ψ(λ_r)` (all `rᵢ ≠ 0`, `ψ ≠ 1`), and for the selection test. The proof is that
  of the Library's `isSupercuspidal_of_distribution_ne_zero`, which uses only a vector `π(f) w ≠ 0`.
  The selection test is a nonzero multiple of a sum of such functions.

Convolution products.

- `convolutionProduct_const_of_idempotent` and `convolutionProduct_cons_of_idempotent`: if
  `e * e = e` and `f * e = f`, the convolution products `e * ⋯ * e` and `f * e * ⋯ * e` are `e`
  and `f`.

Norms at the split place.

- `isNormAssociated_splitCyclicShift_prod`: every `δ ∈ GL_n(F^{l+1})` is associated with the ordered
  product `δ₀ δ₁ ⋯ δ_l` of its coordinates. Indeed `δ` is associated with some `γ`
  (`cyclicNormLemma`), and `γ` is conjugate to that product (`splitAssociatedNorm_coordinate`).

Measures.

- `sigmaOrbitalIntegral_ne_zero_iff_of_isCompatible_smul`: let `E` be a finite algebra over a second
  countable topological field. Whether a σ-orbital integral at `δ` is nonzero depends neither on the
  compatible measures nor on rescaling the ambient measure by a nonzero factor. Here is why:
  - right-invariant Haar measures on the closed σ-centralizer are proportional
    (`exists_eq_smul_of_isMulRightInvariant`);
  - the compatible quotient measures then satisfy `b • ν₂ = a • ν₁`
    (`IsCompatible.smul_eq_smul`);
  - so the orbital integrals scale by `a` and `b`.
- `map_entrywiseContinuousMulEquiv_splitCyclicShift`: every Haar measure on `GL_n(F^l)` is invariant
  under `g ↦ g^σ`. That map preserves the compact open set `κ⁻¹(K₀^l)` for a compact open
  subgroup `K₀` of `GL_n(F)` (`TwistedVanDijk.map_eq_self_of_preimage_eq`).

σ-orbital integrals of split tensors.

- `exists_compatible_sigmaOrbitalIntegral_splitTensor_ne_zero_iff`: let `δ` be σ-regular,
  associated with a regular semisimple `γ`. Take any Haar measure on `GL_n(F^{l+1})` and any
  compatible measures at `δ`. Then there are compatible measures at `γ` for which the σ-orbital
  integral of `ψ₀ ⊗ ⋯ ⊗ ψ_l` at `δ` is nonzero exactly when the orbital integral of `ψ₀ * ⋯ * ψ_l`
  at `γ` is. Proof:
  - The Library's `splitMatching` makes the split tensor and the convolution product concordant
    for the product Haar measure `splitProductMeasure μF`.
  - `regularOrbitalProfileExistence` supplies associated centralizer measures with compatible
    quotients.
  - The previous item handles all other measures.
- `sigmaOrbitalIntegralsVanishOffElliptic_splitTensor`: if `ψ₀ * ⋯ * ψ_l` has vanishing constant
  terms, the σ-orbital integrals of `ψ₀ ⊗ ⋯ ⊗ ψ_l` vanish off the σ-elliptic set. This combines the
  previous item with the Library's `cuspFormOrbitalVanishing` at an associated `γ`, which is
  regular semisimple and not elliptic.
- `sigmaOrbitalIntegral_splitTensor_ne_zero_of_prod_mem`: let `S` be a set of regular elliptic
  elements at which the orbital integrals of `ψ₀ * ⋯ * ψ_l` are nonzero for all compatible
  measures. Then every `δ` whose coordinate product lies in `S` is σ-elliptic, and its σ-orbital
  integrals of `ψ₀ ⊗ ⋯ ⊗ ψ_l` are nonzero for all compatible measures.

Twisted traces at split tensors.

- `entrywiseContinuousMulEquiv σ n`: the topological group automorphism `g ↦ g^σ` of `GL_n(E)`.
- `twistedDistribution_pullback_entrywise_symm`: assume Haar measure `μ` is invariant under
  `θ : g ↦ g^σ`. Then `tr(Π(f ∘ θ⁻¹) ∘ A) = tr(Π(f) ∘ A)` for every σ-intertwiner `A`. The Library's
  `twistedDistribution_comp_equiv` changes variables, and `twistedDistribution_eq_of_equivalent`
  applied to `A : Π ≅ Π ∘ θ` removes the twist of the representation.
- `integratedAction_comp_continuousMulEquiv`: change of variables in the integrated action along a
  topological group isomorphism.
- `integratedAction_tensorPullback_splitTensor_eq_zero`: if `ρ_j(χ_j) = 0` for one `j`, then
  `Π(χ₀ ⊗ ⋯ ⊗ χ_l) = 0`. Under `κ`, `Π` is the external tensor product
  `FiniteTensor.external ρ`, and the pushforward of the Haar measure is a multiple of the product
  measure. The Library's `integratedAction_external_tprod` then shows that `Π(χ₀ ⊗ ⋯ ⊗ χ_l)` sends
  a pure tensor `⨂ vᵢ` to a multiple of `⨂ ρᵢ(χᵢ) vᵢ`, which has a zero factor.
- `pullback_splitTensorTest`: `(χ₀ ⊗ ⋯ ⊗ χ_l) ∘ θ⁻¹` is the split tensor of the rotated family
  `i ↦ χ_{i+1}`.
- `integratedAction_ne_zero_of_twistedDistribution_splitTensorTest_ne_zero`: if
  `tr(Π(χ₀ ⊗ ⋯ ⊗ χ_l) ∘ A) ≠ 0`, then `ρᵢ(χⱼ) ≠ 0` for all `i` and `j`. Rotating the factors does
  not change the twisted trace, by the two previous items and Haar invariance. The rotations act
  transitively on the indices (`isCycle_finRotate_of_le`), so a rotation puts `χⱼ` at position `i`,
  and the twisted trace of an operator that vanishes is `0`.

## Proof of the statement

Let `χ = (f, e, …, e)` and `φ = χ₀ ⊗ ⋯ ⊗ χ_l`.

1. `e * e = e` (`normalizedIndicator_idempotent`). Also `f * e = f`, since `f` is right invariant
   under `K` (`mul_normalizedIndicator_of_rightInvariant`). So `χ₀ * ⋯ * χ_l = f`.
2. **Vanishing constant terms.** `f` has vanishing constant terms
   (`hasVanishingConstantTerms_selectionTest`), and so does a split tensor with one such factor
   (`splitTensorCuspForm`).
3. **Supercuspidal factors.** If `tr(Π(φ) ∘ A) ≠ 0`, then `ρᵢ(f) = ρᵢ(χ₀) ≠ 0` for every `i`, by
   the last auxiliary result. So every `ρᵢ` is supercuspidal by
   `isSupercuspidal_of_integratedAction_selectionTest_ne_zero`.
4. **Vanishing off the σ-elliptic set.** The convolution product `f` has vanishing constant terms,
   so `sigmaOrbitalIntegralsVanishOffElliptic_splitTensor` applies.
5. **The open set.** `S = {γ ∈ I⁺ | D(γ) = A₀}` is open and nonempty (`isOpen_selectionSet`,
   `selectionSet_nonempty`). It consists of regular elliptic elements
   (`isRegularElliptic_of_coordProd_ne_zero`). At its points the orbital integrals of `f` are
   nonzero for all compatible measures (`orbitalIntegral_selectionTest_ne_zero`). Take
   `U = {δ | δ₀ δ₁ ⋯ δ_l ∈ S}`.
   - `U` is open: the ordered product is continuous.
   - `U` is nonempty: it contains `κ⁻¹(γ, 1, …, 1)` for `γ ∈ S`.
   - At each `δ ∈ U`, `sigmaOrbitalIntegral_splitTensor_ne_zero_of_prod_mem` gives σ-ellipticity
     and nonzero σ-orbital integrals.

## Provenance

This is derived content, formulated for this Library. It supplies the local conditions at the
auxiliary split places in two globalizations.

- Henniart–Lemaire, *Changement de base et induction automorphe pour `GL_n` en caractéristique non
  nulle*, Mém. SMF 124 (2011), II.6.16, printed pp. 131–132 (PDF pp. 139–140).
- Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
  Annals of Math. Studies 120 (1989), Chapter 1, §6.3, printed pp. 54–57. On printed p. 57
  (PDF p. 71), the global representation produced by the trace formula has supercuspidal
  component `Π_{v₁} = (π_{v₁})^{⊗ℓ}` at a split place `v₁`.

The split place, the identification `G(E) = G(F)^{l+1}`, the map `φ₁ ⊗ ⋯ ⊗ φ_r ↦ φ₁ * ⋯ * φ_r`,
and the matching of σ-orbital integrals of split tensors with orbital integrals of convolution
products come from:

- Henniart–Lemaire II.2.8 (printed pp. 67–69) and II.2.15 (printed pp. 76–77);
- Arthur–Clozel, Chapter 1, §5 (printed pp. 48–49).

The Library's `SplitMatchingStatement` records this matching.

Differences from the sources:

- The supercuspidality test here is the Library's selection test `1_{I⁺} · ψ(λ_r)`, averaged over
  `r`, which detects supercuspidality through `π(f) ≠ 0`. It is not a matrix coefficient of a
  prescribed supercuspidal representation.
- The tensor factors `ρᵢ` are arbitrary irreducible admissible representations rather than copies
  of one representation.
- No central character is fixed.
