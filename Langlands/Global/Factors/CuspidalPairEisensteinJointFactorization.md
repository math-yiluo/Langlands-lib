# Factorization of the archimedean block-swap integral into local intertwining operators

Module `Langlands.Global.Factors.CuspidalPairEisensteinJointFactorization`.

## Purpose

Let `F` be a number field with compact adele quotient, `T` and `T'` cuspidal operator
realizations of ranks `r + 1` and `t + 1`, `D` and `Dd` cuspidal spectral presentations of `T`
and of `dualRealization T'`, and `φ` a section of the cuspidal-pair Eisenstein series
(`IsSection T T' φ`) on `GL_N(𝔸)`, `N = r + t + 2`. Let `S` be a finite set of finite places. The
archimedean block-swap integral (module `GeneralLinearResidualBlockSwapArchimedeanReduction`)

`blockSwapArchimedeanIntegral r t S φ s g = ∫ blockSwapSemilocalIntegral r t S φ s g (archimedeanMatrix F r t X) d(archimedeanOpenCellHaar F r t)(X)`

integrates the twisted kernel of `φ` over the open cell of the interchange of the two blocks at
all infinite places, and over the local open cells at the places of `S`. This module proves that,
for `Re s` large, it is a finite sum of products of local intertwining operators: Shahidi's
operators at the places of `S` and the archimedean intertwining integrals at all infinite places,
combined by one joint realization of the pair of cusp forms.

This is the factorization used in C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de
GL(n)*, Ann. Sci. ÉNS (4) 22 (1989). In §II.1, pp. 643–644, global induction is realized by
functions from the maximal compact subgroup to the space of the cuspidal Levi representation,
and the global normalization factors are products of local factors. At the opening of §III.1,
pp. 649–650, a finite set of places is chosen at the bottom of p. 649, outside which the
representations are unramified and the sections spherical, and the paragraph preceding
Lemma III.1 on p. 650 expresses the action of the normalized global operator through the product
of the normalized local operators at the chosen places. In the present setting the retained
places are the finite places in `S` together with all infinite places. The local operator at a
place `v ∈ S` is Shahidi's two-block intertwining integral, F. Shahidi, *Fourier transforms of
intertwining operators and Plancherel measures for GL(n)*, Amer. J. Math. 106 (1984), 67–111,
(0.1), p. 72, in the Library's smooth normalized model (`shahidiIntertwining`; see the Markdown
of `Langlands.Representation.Shahidi.Induction` for its relation to the printed exponents). The
local operator at an infinite place is the Library's archimedean intertwining integral
`IsIntertwiningIntegral`. The statement and its proof are derived: the paper uses the
factorization without writing it out for a section that is not a pure tensor.

## Notation

- `ι_S(y) = blockSemilocal r t S y` for local matrices `y = (y_v)_{v ∈ S}`, and
  `ι_∞(g') = jointInclusion N g'` for archimedean matrices `g' = (g'_i)_i` at the indexed
  infinite places `i : Index F`, with fields `placeField i`.
- `Θ = cuspidalJointRealization e₀ e₁`, the joint realization of the pair of cusp forms on
  `PairFinite T (dualRealization T') ⊗ ⨂_i LeviCoefficients (π i)` (module
  `CuspidalPairEisensteinJointRealization`), for blocks `π i` and block isomorphisms `e₀`, `e₁`.
  `T_Θ = jointTransport (fun _ => placeParameter r t s) Θ` is its transport.
- `σ = LocalJacquet.swapBlocks` and `Θ^σ = jointPermuted σ Θ`, transported at the permuted
  parameter `permutedParameter σ (placeParameter r t s)`.
- `A_v(s)` for `v ∈ S` is Shahidi's operator
  `(padicData v).shahidiIntertwining hm hn s (π₁ v) (π₂ v) (modulusScaling v (μS v)) (padicSmooth v (D.localFactor v)) (padicSmooth v (Dd.localFactor v))`
  for the additive Haar measure `μS v` on the local `(t + 1) × (r + 1)` matrices, where
  `padicData v` is the canonical topological data of the completion at `v` and `π₁ v`, `π₂ v` are
  the local factors of `D` and `Dd` at `v`. The arguments `modulusScaling` and `padicSmooth` are
  proofs (private theorems of the module `CuspidalPairEisensteinPadicSemilocalIntertwining`), as
  in the Library's `PadicSemilocalBlockSwapIntertwiningStatement`.
- `h_g = blockSwapFiniteBase r t S g`: the point `w g`, `w = openCellWeyl F r t`, with its
  components at the places of `S` and at all infinite places replaced by the identity.

## The statement

`JointBlockSwapFactorizationStatement r t e₀ e₁ D Dd S φ μS μ`, for additive Haar measures `μS v`
at the places of `S` and `μ i` on the local fields `placeField i`, says: there is `a : ℝ` such that
for every `s` with `a < Re s` and every `g` for which the joint kernel

`(X, Y) ↦ blockSwapTwistedKernel φ s g (archimedeanMatrix F r t X + localMatricesHom r t S Y)`

is integrable for `archimedeanOpenCellHaar F r t` times `Measure.pi fun v : S => localBlockSwapMeasure r t v`,
there are `d : ℕ`, source sections `f_fin j v` in the convergence domain
`shahidiSourceDomain hm hn s (π₁ v) (π₂ v) (μS v)` of (0.1) at each `v ∈ S`, linear maps
`Λ_j : (⨂_{v ∈ S} PairSpace D Dd v) →ₗ[ℂ] PairFinite T (dualRealization T')` and induced
`K`-finite vectors `f_inf j i ∈ inducedKFinite (π i) (placeParameter r t s)` such that

(i) for all `y` and `g'`,

`twisted φ s (ι_S(y) ι_∞(g') h_g) = (∏_{v ∈ S} determinantTwist v s (y_v)) · Σ_j T_Θ(Λ_j(⊗_v shahidiSourceEval (f_fin j v) (y_v)) ⊗ (⊗_i f_inf j i))(g')`;

(ii) for every family `A = (A_i)_i` of intertwining maps
`A_i : InducedMap (π i) (placeParameter r t s) (permutedBlocks σ (π i)) (permutedParameter σ (placeParameter r t s))`
with `IsIntertwiningIntegral (μ i) σ (π i) (placeParameter r t s) (A i)` for all `i`,

`blockSwapArchimedeanIntegral r t S φ s g = c · (∏_{v ∈ S} determinantTwist v s (y_v) · padicBlockSwapMeasureRatio v (μS v)) · Σ_j T_{Θ^σ}(Λ_j(⊗_v pairFlip.symm (shahidiTargetEval (A_v(s) (f_fin j v)) (y_v))) ⊗ (⊗_i openCellIntertwining (A i) (f_inf j i)))((g_i)_i)`,

where `c = jointCellFactor r t μ`, `y_v = padicBlockSwapPoint v 0 g` and
`g_i = (placeModel i).component g`.

The same `d`, `f_fin`, `Λ`, `f_inf` and `Θ` serve (i) and (ii), and they are chosen before the
family `A`.

### The form of the statement

- **The joint realization.** `Θ` is not an existential output: it is the canonical
  `cuspidalJointRealization e₀ e₁` of the two cusp forms, for every choice of blocks and block
  isomorphisms taken as arguments. The finite coefficients lie in
  `PairFinite T (dualRealization T')`, the tensor product of the finite factors of the two cusp
  forms, and the local source values at `S` enter through the linear maps `Λ_j`; the Markdown of
  the module `CuspidalPairEisensteinJointSections` explains why the smaller coefficient space
  `⨂_{v ∈ S} PairSpace D Dd v` does not suffice.
- **The domain of Shahidi's operator.** The sections `f_fin j v` are elements of
  `shahidiSourceDomain`, since `A_v(s)` is defined there. For `a < Re s` the domain is the whole
  source space at every `v ∈ S` (`exists_shahidiSourceDomain_eq_top`), so this is no restriction,
  and `(f_fin j v).val` is the source section that appears in (i).
- **The sign at the infinite places.** The archimedean operators enter as
  `openCellIntertwining (A i) f = A i (translateByBlockScalar (LocalJacquet.swapSigns (placeField i) t) f)`
  (module `JointOpenCell`). The integral over the open cell uses the representative
  `openCellWeyl`, while `IsIntertwiningIntegral` is built with the inverse Tits lift; the two
  differ by the central sign block scalar `swapSigns`. This is the same translation as in the
  one-place section `intertwiningSection` of `placeIntegral_eq_intertwiningIntegral` (module
  `CuspidalPairEisensteinArchimedeanBridge`).
- **The constant.** `c = jointCellFactor r t μ` (module `CuspidalPairEisensteinJointCell`) is
  defined directly as the Haar scalar factor of `archimedeanOpenCellHaar F r t` relative to the
  image of the product over the indexed places of the entrywise measures built from the `μ i`. It
  is positive (`jointCellFactor_pos`) and depends only on the measures.
- **The infinite places.** The real and the complex places form one family indexed by
  `Index F`, with fields `placeField i`.

This module does not prove the specializations to one infinite place or to `S = {v}`.

## The theorem

`jointBlockSwapFactorization e₀ e₁ D Dd S hφ hspan he₀ he₁ hirr hπ₁ hπ₁simple hπ₂ hπ₂simple μS μ`
proves
`JointBlockSwapFactorizationStatement r t e₀ e₁ D Dd S φ μS μ` under these hypotheses:
`IsSection T T' φ`; `HasFiniteSliceSpan D.finiteSlice.subspace Dd.finiteSlice.subspace φ`; the
block models `IsBlockModel` of `e₀ i` and `e₁ i` at every infinite place; irreducibility and
admissibility of the blocks `π i k`; and, for `v ∈ S`, admissibility of `D.localFactor v` and
`Dd.localFactor v` and simplicity of their modules over the group algebra. The integrability of
the joint kernel is the hypothesis inside the statement; the integrability of the terms, of the
slices and of the partial integrals is derived.

*Proof.*

1. *The half-plane.* At each `v ∈ S`, `exists_shahidiSourceDomain_eq_top` gives `a_v` such that
   the convergence domain of (0.1) is the whole source space for `a_v < Re s` (the Library's
   convergence of Shahidi's integral, `shahidiIntertwiningConvergence`, under admissibility and
   simplicity, for any additive Haar measure). `isSlotIntegrable_cuspidalJoint` gives `c₁` such
   that `Θ` is slot integrable (`IsSlotIntegrable`) at the parameters `placeParameter r t s` for
   `c₁ < Re s`. The bound is `a = Σ_{v ∈ S} |a_v| + |c₁|`.
2. *The sections and (i).* For given `s` and `g`, `exists_sourceDomain_sections` applies
   `jointLocalSections` (module `CuspidalPairEisensteinJointSections`) at the base point `h_g`,
   which is trivial at the places of `S` (`comp_blockSwapFiniteBase`) and at the infinite places
   (`infinite_blockSwapFiniteBase`), and regards the source sections as elements of the domain.
   This gives `d`, `f_fin`, `Λ`, `f_inf` and (i).
3. *(ii).* `blockSwapArchimedeanIntegral_eq_sum` derives (ii) from (i), the integrability of the
   joint kernel and the slot integrability of `Θ`:
   - The change of variables `integral_archimedeanOpenCellHaar` writes the archimedean integral
     as `c` times the integral, for `jointCellMeasure r t μ`, of the semilocal integral at
     `archimedeanMatrix F r t (jointMatrix r t X)`.
   - By Fubini (`Integrable.prod_right_ae`) and `ae_jointMatrix`, for almost every family `X` the
     kernel is integrable in the finite variables. For such `X`, `semilocalIntegral_jointMatrix`
     gives the semilocal integral as `K · G(X)`, where
     `K = ∏_{v ∈ S} determinantTwist v s (y_v) · padicBlockSwapMeasureRatio v (μS v)` and
     `G(X) = Σ_j T_Θ(c_j ⊗ (⊗_i f_inf j i))((w_i u'(X_i) g_i)_i)` with
     `c_j = Λ_j(⊗_v pairFlip.symm (shahidiTargetEval (A_v(s) (f_fin j v)) (y_v)))`,
     `w_i = LocalJacquet.openCellWeyl (placeField i) r t` and
     `u'(X_i) = LocalJacquet.openCellUnipotent (placeField i) r t (X_i)`.
   - If `K = 0` both sides vanish. Otherwise `G` is integrable for `jointCellMeasure r t μ`: the
     semilocal integral is integrable in the archimedean variable
     (`Integrable.integral_prod_left`), hence so is its composite with `jointMatrix`
     (`integrable_comp_jointMatrix`), and `G` agrees almost everywhere with `K⁻¹` times it.
   - The Library's `integral_sum_jointTransport_openCell` (module `JointOpenCell`), applied with
     the realization transport law `realizationTransport` (module `RealizationTransportProof`),
     the joint realization property `isJointRealization_cuspidalJoint`, the admissibility of the
     blocks, the intertwining integrals `A i` and the slot integrability, evaluates
     `∫ G d(jointCellMeasure r t μ)` as
     `Σ_j T_{Θ^σ}(c_j ⊗ (⊗_i openCellIntertwining (A i) (f_inf j i)))((g_i)_i)`.

## Auxiliary results

- `blockSwapFiniteBase r t S g`: the base point `h_g`, namely
  `AdelicGL.ofFinite (AdelicGL.finite (w g · semilocalAt S ((w g)_v⁻¹)_{v ∈ S}))`.
  `infinite_blockSwapFiniteBase`: its infinite part is `1`. `comp_blockSwapFiniteBase`: its
  component at `v ∈ S` is `1`. `comp_blockSwapFiniteBase_of_notMem`: its component at `v ∉ S` is
  that of `w g`.
- `padicBlockSwapPoint_archimedeanMatrix v X g`: the local block-swap point at a finite place
  does not depend on the archimedean matrix:
  `padicBlockSwapPoint v (archimedeanMatrix F r t X) g = padicBlockSwapPoint v 0 g`.
- `padicBlockSwapSemilocalAway_jointMatrix S X g`: the base point of the semilocal integral at the
  assembled matrix is `ι_∞((w_i u'(X_i) g_i)_i) · h_g`. *Proof.* Compare finite parts and
  components at the indexed places (`ext_placeModel`, `component_openCellUnipotent_jointMatrix`).
- `placeParameter_sub s`: the difference of the two archimedean parameters is `s`.
- `eq_of_mem_permutationInversions_swapBlocks`: the only inversion of the interchange of two
  blocks is `(0, 1)`.
- `exists_shahidiSourceDomain_eq_top`: step 1, at one place of `S`; it applies the private
  theorem `shahidi_convergence_addHaar` of the module
  `CuspidalPairEisensteinPadicSemilocalIntertwining` to the canonical topological data of the
  completion.
- `semilocalIntegral_jointMatrix`: the semilocal integral at an assembled matrix, as in step 3.
  *Proof.* The kernel at `localMatricesHom r t S Y + archimedeanMatrix F r t (jointMatrix r t X)`
  is `twisted φ s` at `ι_S(·)` times the semilocal base point
  (`blockSwapTwistedKernel_localMatricesHom`), which is `ι_∞((w_i u'(X_i) g_i)_i) h_g` by the
  previous item; (i) expands it, and `determinantTwist_blockSwap` evaluates the determinant
  characters at the local block-swap points. The private theorem `semilocalIntegral_of_kernel`
  of `CuspidalPairEisensteinPadicSemilocalIntertwining` (Fubini over the places of `S` and
  Shahidi's integral at each place) then gives the product of the local operators, and
  `padicBlockSwapPoint_archimedeanMatrix` replaces the points by `y_v`.
- `isSlotIntegrable_cuspidalJoint`: step 1 for `Θ`. *Proof.* `exists_isModerate_cuspidalJoint`
  gives one exponent of moderate growth for all slot maps of `Θ`, and `exists_isSlotIntegrable`
  gives the bound; by `eq_of_mem_permutationInversions_swapBlocks` and `placeParameter_sub` its
  condition on the inversions of `σ` is `c₁ < Re s`.
- `blockSwapArchimedeanIntegral_eq_sum`: step 3.
- `exists_sourceDomain_sections`: step 2.

The module uses Borel σ-algebras on the matrices over the infinite adeles and on the completions
at the finite places as local instances. It opens the private theorems
`semilocalIntegral_of_kernel`, `padicAdmissible`, `shahidi_convergence_addHaar`,
`modulusScaling` and `padicSmooth` of `CuspidalPairEisensteinPadicSemilocalIntertwining`, the
private theorem `component_openCellWeyl` of `CuspidalPairEisensteinArchimedeanBridge`, and private
additive group instances of `CuspidalPairEisensteinPadicLocalSlice`.
