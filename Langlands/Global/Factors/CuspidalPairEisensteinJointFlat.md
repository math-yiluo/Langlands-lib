# Flat sections in the factorization of the archimedean block-swap integral

Module `Langlands.Global.Factors.CuspidalPairEisensteinJointFlat`.

## Purpose

The setting is that of the module `CuspidalPairEisensteinJointFactorization`: `F` is a number
field with compact adele quotient, `T` and `T'` are cuspidal operator realizations of ranks
`r + 1` and `t + 1`, `D` and `Dd` are cuspidal spectral presentations of `T` and of
`dualRealization T'`, `φ` is a section of the cuspidal-pair Eisenstein series on `GL_N(𝔸)`,
`N = r + t + 2`, and `S` is a finite set of finite places. That module proves
`JointBlockSwapFactorizationStatement`: for `Re s` large, the archimedean block-swap integral
`blockSwapArchimedeanIntegral r t S φ s g` is a finite sum of products of Shahidi's operators at
the places of `S` and of the archimedean intertwining integrals at all infinite places. There
the local data (source sections at the places of `S`, linear maps into the finite parts of the
cusp forms, `K`-finite induced vectors at the infinite places) are chosen for each `s` and each
`g` separately.

This module chooses the local data once for each `g`, at the base parameter `s₀ = 0`, and moves
them to every `s` by maps that keep their restriction to the maximal compact subgroup: the flat
shift `padicFlatShift` of Shahidi sections at the finite places and the flat transport
`flatTransport` of `K`-finite induced vectors at the infinite places. With these data, the
section near the base point is expanded for every `s` (`jointFlatSections`), and the
factorization holds with one bound `a` for all `g` and with data that do not depend on `s`
(`JointBlockSwapFlatFactorizationStatement`, proved by `jointBlockSwapFlatFactorization`).

The statement is derived. In C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*,
Ann. Sci. ÉNS (4) 22 (1989), §II.1, pp. 643–644, global induction is realized by functions from
the maximal compact subgroup to the space of the cuspidal Levi representation, so that a section
is carried from one parameter to another by keeping its restriction to that subgroup. At the
opening of §III.1, pp. 649–650, the global intertwining operator is expressed through the local
operators at a finite set of places. This module combines the two: it writes the factorization of
`CuspidalPairEisensteinJointFactorization` (whose retained places are the finite places in `S`
together with all infinite places) through local data carried along in this way.

## Notation

- `ι_S(y) = blockSemilocal r t S y` for local matrices `y = (y_v)_{v ∈ S}`, and
  `ι_∞(g') = jointInclusion N g'` for archimedean matrices `g' = (g'_i)_i` at the indexed
  infinite places `i : Index F`, with fields `placeField i`.
- `h = blockSwapFiniteBase r t S g`, the base point of the module
  `CuspidalPairEisensteinJointFactorization`; its components at the places of `S` and at all
  infinite places are the identity.
- `H^s = heightPower F r t s`, Shahidi's power of the height (module
  `CuspidalPairEisensteinSeries`), and `twisted φ s g = φ g · H^s(g)` is the section multiplied
  by the height power.
- `bal z = balancedTwoBlockParameter z = (z/2, -z/2)`, the balanced parameter of Shahidi's
  two-block induction (module `CocycleShahidiSource`), and, at a finite place `v`,
  `ι_v^s(y) = iwasawaTwist (padicData v) B₀ (bal s - bal 0) y`, the Iwasawa twist of
  `y ∈ GL_N(F_v)` by the difference of the balanced parameters (module `CompactExtension`).
  Here `padicData v` is the canonical topological data of the completion at `v`, and
  `B₀ = Shahidi.twoBlocks (r + 1) (t + 1) _ _`.
- `dT_v(s) = determinantTwist v s`, the character `|det y|_v^{s(t-r)/(2N)}` of the module
  `CuspidalPairEisensteinPadicSection`.
- `w_i^s(g'_i) = (blockFlatWeight (placeField i) (blockShape r t)).toFun (placeParameter r t s) (g'_i)`,
  the block flat weight (module `BlockFlatWeight`) at the archimedean parameter
  `placeParameter r t s` (module `CuspidalPairEisensteinArchimedeanSection`).
- `Θ = cuspidalJointRealization e₀ e₁`, `T_Θ^s = jointTransport (fun _ => placeParameter r t s) Θ`,
  `σ = LocalJacquet.swapBlocks`, `Θ^σ = jointPermuted σ Θ` and Shahidi's operator `A_v(s)` at
  `v ∈ S` are as in the Markdown of `CuspidalPairEisensteinJointFactorization`.
- `F_v^s = padicFlatShift D Dd v 0 s` and
  `F_i^s = flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i) (placeParameter r t 0) (placeParameter r t s)`.

## Flat shifts and flat transports

**Finite places.** For smooth representations `ρ₀`, `ρ₁` of `GL_{m+1}` and `GL_{n+1}` of a
`p`-adic field `K`, `shahidiFlatShift h₀ h₁ z₀ z` is the linear map from Shahidi's source space
at `z₀` to the one at `z`

`shahidiFlatShift h₀ h₁ z₀ z = E_z ∘ extendParameterEquiv (bal z₀) (bal z) ∘ E_{z₀}⁻¹`,

where `E_z = balancedShahidiSourceEquiv T₀ _ _ π₀ π₁ z` identifies the induced space of the two
blocks at `bal z` with Shahidi's source space at `z`, and `extendParameterEquiv` (module
`AdjacentIntegralComparison`) is the flat extension between induced spaces.

- `shahidiSourceEval_shahidiFlatShift`: the value of the flat shift at `g` is
  `iwasawaTwist T₀ B₀ (bal z - bal z₀) g` times the value of the section at `g`. *Proof.* The
  Library's `balancedShahidiSourceEval_flat`, applied to `E_{z₀}⁻¹ f`.
- `shahidiSourceEval_shahidiFlatShift_of_mem`: on the maximal compact subgroup the values are
  unchanged, since the Iwasawa twist is `1` there (`iwasawaTwist_of_mem`).
- `isFlatShahidiSourceFamily_shahidiFlatShift`: the flat shifts of a section at `0` form a flat
  family in the sense of the Library's `IsFlatShahidiSourceFamily` (module
  `ShahidiBalancedJacquetStatement`).

`padicFlatShift D Dd v s₀ s` is `shahidiFlatShift` for the local factors `π₁ v`, `π₂ v` of `D` and
`Dd` at `v`, with the smoothness proofs given by the private theorem `padicSmooth`.
`shahidiSourceEval_padicFlatShift`, `shahidiSourceEval_padicFlatShift_of_mem` and
`isFlatShahidiSourceFamily_padicFlatShift` are the three results above at `v`, and
`linearMap_tprod_shahidiSourceEval_padicFlatShift` evaluates a linear map `Λ` on the tensor
product over the places of `S` at the pure tensor of the values of the flat shifts at `y`:

`Λ(⊗_v eval_s(F_v^s f_v)(y_v)) = (∏_{v ∈ S} ι_v^s(y_v)) · Λ(⊗_v eval_0(f_v)(y_v))`.

**Infinite places.** For an `RCLike` field `𝕜`, a block shape `B` and blocks `π`:

- `blockFlatWeight_parabolic_mul`: the block flat weight of exponent `t` at `p k`, for `p` in the
  parabolic subgroup and `k` in the maximal compact subgroup, is `leviPower B t` of the Levi
  projection of `p`. *Proof.* Write `p` as a unipotent element times the embedded Levi
  projection (`LeviTensor.eq_unipotent_mul_leviEmbedding`) and apply `FlatWeight.toFun_iwasawa`.
- `leviTensorSlice_flatTransport`: the flat transport from `s` to `t` keeps the Levi tensor slice
  `leviTensorSlice · k` at every `k` of the maximal compact subgroup. *Proof.* The Library's
  `compactRestriction_flatTransport`, through the private map `tensorCoordinates` of the module
  `LeviRealization`.
- `jointTransport_flatTransport`: for a family of places `ι`, replacing the sections `f i` by
  their flat transports from `s i` to `t i` multiplies the joint transport at `g` by
  `∏_i (blockFlatWeight (𝕜 i) B).toFun (t i - s i) (g i)`. *Proof.* In the Iwasawa decomposition
  `g i = P_i K_i` (`iwasawaParabolic`, `iwasawaCompact`), `jointValue_tmul_tprod` writes the joint
  transport through the inducing characters at the Levi projections of the `P_i` and the Levi
  tensor slices at the `K_i`. The slices are unchanged, the inducing character at `t i` is
  `leviPower B (t i - s i)` times the one at `s i` (`inducingCharacter_add`), and that power is the
  block flat weight at `g i` by `blockFlatWeight_parabolic_mul`.
- `jointTransport_smul_tmul_flatTransport`: the same with a scalar `a` on the first tensor factor,
  which comes out in front.

## The height at the places of `S` and at the infinite places

- `heightPower_blockAt_mul`: if `z ∈ GL_N(𝔸)` has identity component at the finite place `v`, then
  `H^s(blockAt F r t v y · z) = dT_v(s)(y) · ι_v^s(y) · H^s(z)`. *Proof.* Write `y = q k` with `q`
  in Shahidi's parabolic subgroup and `k` in the maximal compact subgroup
  (`exists_parabolic_mul_maximalCompact`). Then `ι_v^s(y)` is the parabolic twist of `q`
  (`iwasawaTwist_mul`) and `dT_v(s)(k) = 1` (`determinantTwist_eq_one_of_integral`). The adelic
  image of `k` commutes with `z` (`commute_adelicAt`) and lies in the standard compact subgroup
  (private `blockAt_mem_standardCompact`), so it does not change the height
  (`heightPower_mul_compact`). The adelic image of `q` is a unipotent element times an element of
  the Levi subgroup (private `blockAt_parabolic`); the unipotent element does not change the height
  (`heightPower_unipotent_mul`), and the Levi element multiplies it by the power of the Levi
  character (private `heightPower_parabolic_mul` of `CuspidalPairEisensteinArchimedeanSection`).
  `exp_log_leviCharacter_localLevi` identifies that power with `dT_v(s)(q) · ι_v^s(q)`.
- `exp_log_leviCharacter_localLevi`: at a matrix `p` of Shahidi's parabolic subgroup at `v`,
  `exp(s/N · log χ(p)) = dT_v(s)(p) · parabolicTwist (padicData v) B₀ (bal s - bal 0) p`, where `χ`
  is the Levi character `leviCharacter F (blockShape r t)` at the adelic Levi element of `p`.
  *Proof.* The private identity `levFactor_eq_determinantTwist_mul` of the module
  `CuspidalPairEisensteinPadicSection` at `s` and at `0`; at `0` it determines the common
  nonzero factor, which is cancelled.
- `heightPower_blockSemilocal_mul`: if `z` has identity components at the places of `S`, then
  `H^s(ι_S(y) · z) = (∏_{v ∈ S} dT_v(s)(y_v) · ι_v^s(y_v)) · H^s(z)`. *Proof.* Induction over the
  subsets of `S`, with `blockSemilocal_update_mul_left` and `heightPower_blockAt_mul`.
- `heightPower_jointInclusion_mul`: if `h` has identity infinite part, then
  `H^s(ι_∞(g') · h) = (∏_i w_i^s(g'_i)) · H^s(h)`. *Proof.* Induction over the sets of indexed
  infinite places, with `jointInclusion_update` and the private theorem `heightPower_place` of
  `CuspidalPairEisensteinArchimedeanSection` at one infinite place.
- `heightPower_zero`, `twisted_zero`, `determinantTwist_zero`, `placeParameter_zero`: at `s = 0`
  the height power and the determinant characters are `1`, the twisted section is `φ`, and the two
  archimedean parameters vanish.

## Flat joint local sections

`jointFlatSections e₀ e₁ D Dd S hφ hspan he₀ he₁ g`, under the hypotheses of the Library's
`jointLocalSections` (`IsSection T T' φ`, `HasFiniteSliceSpan`, and the block models of `e₀ i` and
`e₁ i` at every infinite place), gives `d : ℕ`, Shahidi source sections `f_fin j v` at the base
parameter `0` at the places `v ∈ S`, linear maps
`Λ_j : (⨂_{v ∈ S} PairSpace D Dd v) →ₗ[ℂ] PairFinite T (dualRealization T')` and induced `K`-finite
vectors `f_inf j i ∈ inducedKFinite (π i) (placeParameter r t 0)` such that for every `s`, all `y`
and all `g'`

`twisted φ s (ι_S(y) ι_∞(g') h) = (∏_{v ∈ S} dT_v(s)(y_v)) · (H^s(h) · Σ_j T_Θ^s(Λ_j(⊗_v eval_s(F_v^s f_fin j v)(y_v)) ⊗ (⊗_i F_i^s f_inf j i))(g'))`.

*Proof.* `jointLocalSections` at the parameter `0` and the base point `h`, which is trivial at the
places of `S` (`comp_blockSwapFiniteBase`) and at the infinite places
(`infinite_blockSwapFiniteBase`), gives the data and, by `twisted_zero` and
`determinantTwist_zero`,

`φ(ι_S(y) ι_∞(g') h) = Σ_j T_Θ^0(Λ_j(⊗_v eval_0(f_fin j v)(y_v)) ⊗ (⊗_i f_inf j i))(g')`.

The point `ι_∞(g') h` is trivial at the places of `S`, so `heightPower_blockSemilocal_mul` and
`heightPower_jointInclusion_mul` give

`H^s(ι_S(y) ι_∞(g') h) = (∏_{v ∈ S} dT_v(s)(y_v) · ι_v^s(y_v)) · ((∏_i w_i^s(g'_i)) · H^s(h))`.

On the other side, `linearMap_tprod_shahidiSourceEval_padicFlatShift` and
`jointTransport_smul_tmul_flatTransport` give, for each `j`,

`T_Θ^s(Λ_j(⊗_v eval_s(F_v^s f_fin j v)(y_v)) ⊗ (⊗_i F_i^s f_inf j i))(g') = (∏_{v ∈ S} ι_v^s(y_v)) · ((∏_i w_i^s(g'_i)) · T_Θ^0(Λ_j(⊗_v eval_0(f_fin j v)(y_v)) ⊗ (⊗_i f_inf j i))(g'))`,

since `placeParameter r t s - placeParameter r t 0 = placeParameter r t s`. Multiplying
`φ = twisted φ 0` by the height and collecting the scalars
(`sum_mul_prod_mul_eq_prod_mul_sum`) gives the claim. Thus the scalar `H^s(h)` in front of the sum
is the part of the height that is not absorbed by the flat shifts at the places of `S` and the flat
transports at the infinite places.

## The statement

`JointBlockSwapFlatFactorizationStatement r t e₀ e₁ D Dd S φ μS μ`, for additive Haar measures
`μS v` on the local `(t + 1) × (r + 1)` matrices at the places of `S` and `μ i` on the fields
`placeField i`, says: there is `a : ℝ` such that for every `g` there are `d`, `f_fin`, `Λ` and
`f_inf` as in `jointFlatSections` (at the base parameters `0` and `placeParameter r t 0`) such that
for every `s`:

(i) the expansion of `jointFlatSections` holds at `s`; and

(ii) if `a < Re s`, then every flat shift `F_v^s f_fin j v` lies in the convergence domain
`shahidiSourceDomain hm hn s (π₁ v) (π₂ v) (μS v)` of Shahidi's integral, and, whenever the joint
kernel `(X, Y) ↦ blockSwapTwistedKernel φ s g (archimedeanMatrix F r t X + localMatricesHom r t S Y)`
is integrable for `archimedeanOpenCellHaar F r t` times
`Measure.pi fun v : S => localBlockSwapMeasure r t v`, for every family `A = (A_i)_i` of
intertwining maps with `IsIntertwiningIntegral (μ i) σ (π i) (placeParameter r t s) (A i)` for all
`i`,

`blockSwapArchimedeanIntegral r t S φ s g = c · ((∏_{v ∈ S} dT_v(s)(y_v) · padicBlockSwapMeasureRatio v (μS v)) · (H^s(h) · Σ_j T_{Θ^σ}(Λ_j(⊗_v pairFlip.symm (shahidiTargetEval (A_v(s)(F_v^s f_fin j v)) (y_v))) ⊗ (⊗_i openCellIntertwining (A i) (F_i^s f_inf j i)))((g_i)_i)))`,

where `c = jointCellFactor r t μ`, `y_v = padicBlockSwapPoint v 0 g`, `g_i = (placeModel i).component g`
and `T_{Θ^σ}` is the joint transport of `Θ^σ` at the permuted parameter
`permutedParameter σ (placeParameter r t s)`.

### The form of the statement

- **Uniformity.** The bound `a` does not depend on `g`, and the data `d`, `f_fin`, `Λ`, `f_inf` do
  not depend on `s`: they are chosen before `s`, at the base parameter `0`. The dependence on `s`
  of the right side of (ii) is through the flat shifts and flat transports, Shahidi's operators
  and the `A_i` at `s`, the characters `dT_v(s)` and the scalar `H^s(h)`.
- **The scalar `H^s(h)`.** It comes from the height in `twisted φ s = φ · H^s`: the flat shifts
  and the flat transports keep the values on the maximal compact subgroups, so the part of the
  height at the places of `S` and at the infinite places is carried by them, and the height of the
  base point `h` remains as a scalar.
- **The domain of Shahidi's operator.** As in `JointBlockSwapFactorizationStatement`, `A_v(s)` is
  applied to the flat shift as an element of `shahidiSourceDomain`, with the membership proof
  `hmem` provided by (ii).
- **The other conventions** (the canonical joint realization `Θ`, the sign `swapSigns` in
  `openCellIntertwining`, the constant `jointCellFactor r t μ`, the indexing of the infinite
  places by `Index F`) are those of `JointBlockSwapFactorizationStatement`; see the Markdown of
  `CuspidalPairEisensteinJointFactorization`.

## The theorem

`jointBlockSwapFlatFactorization e₀ e₁ D Dd S hφ hspan he₀ he₁ hirr hπ₁ hπ₁simple hπ₂ hπ₂simple μS μ`
proves `JointBlockSwapFlatFactorizationStatement r t e₀ e₁ D Dd S φ μS μ` under the hypotheses of
`jointBlockSwapFactorization`: `IsSection T T' φ`;
`HasFiniteSliceSpan D.finiteSlice.subspace Dd.finiteSlice.subspace φ`; the block models
`IsBlockModel` of `e₀ i` and `e₁ i` at every infinite place; irreducibility and admissibility of
the blocks `π i k`; and, for `v ∈ S`, admissibility of `D.localFactor v` and `Dd.localFactor v`
and simplicity of their modules over the group algebra.

*Proof.*

1. *The bound.* `exists_shahidiSourceDomain_eq_top` gives `a_v` at each `v ∈ S` such that the
   convergence domain is the whole source space for `a_v < Re s`, and
   `isSlotIntegrable_cuspidalJoint` gives `c₁` such that `Θ` is slot integrable at
   `placeParameter r t s` for `c₁ < Re s` (both from `CuspidalPairEisensteinJointFactorization`).
   The bound is `a = Σ_{v ∈ S} |a_v| + |c₁|`, which does not depend on `g`.
2. *The data and (i).* For given `g`, `jointFlatSections` gives `d`, `f_fin`, `Λ`, `f_inf` and (i)
   for every `s`.
3. *(ii).* For `a < Re s` the flat shifts lie in the domain by step 1. The expansion (i) is an
   expansion of the form required by `blockSwapArchimedeanIntegral_eq_sum` of
   `CuspidalPairEisensteinJointFactorization`, with the source sections `F_v^s f_fin j v`, the
   linear maps `H^s(h) • Λ_j` and the induced vectors `F_i^s f_inf j i`; `sum_apply_smul_tmul`
   moves the scalar `H^s(h)` inside. That theorem, with the integrability of the joint kernel and
   the slot integrability of step 1, gives the integral, and `sum_apply_smul_tmul` moves `H^s(h)`
   back out of the sum.

## Auxiliary results

- `linearMap_tprod_eq_prod_smul`: a linear map out of a tensor product takes the pure tensor of
  `c i • x i` to `(∏ c i)` times its value at the pure tensor of the `x i`.
- `sum_apply_smul_tmul`: `Σ_j L((c • Λ_j)(x_j) ⊗ z_j)(g) = c · Σ_j L(Λ_j(x_j) ⊗ z_j)(g)` for a
  linear map `L` into functions.
- `sum_mul_prod_mul_eq_prod_mul_sum`: the identity of complex numbers that collects the scalars in
  `jointFlatSections`: if `a_j = (∏ w) · (W · b_j)` for all `j`, then
  `(Σ b) · ((∏ d w) · (W · H)) = (∏ d) · (H · Σ a)`.

The module uses Borel σ-algebras on the matrices over the infinite adeles and on the completions
at the finite places as local instances, as in `CuspidalPairEisensteinJointFactorization`, and the
Library's `leviCoefficientsAddCommGroup` and `jointFiniteGroup` as local instances. It opens the
private theorems `padicSmooth` and `modulusScaling` of
`CuspidalPairEisensteinPadicSemilocalIntertwining`, `heightPower_parabolic_mul` and
`heightPower_place` of `CuspidalPairEisensteinArchimedeanSection`, `blockAt_mem_standardCompact`
and `blockAt_parabolic` of `CuspidalPairEisensteinPadicLocalSlice`,
`levFactor_eq_determinantTwist_mul` of `CuspidalPairEisensteinPadicSection`, the private map
`tensorCoordinates` of `LeviRealization`, and private additive group instances of
`CuspidalPairEisensteinPadicLocalSlice`.
