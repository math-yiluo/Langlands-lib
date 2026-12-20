# Flat factorization from joint expansions at parameter zero

`HasJointBaseSections`, `jointFlatSections_of_base` and
`jointBlockSwapFlatFactorization_of_base` use the notation and the flat
shifts of [the joint flat factorization](CuspidalPairEisensteinJointFlat.md).
The input on `φ` is a joint expansion at the base parameter rather than
separate assumptions that `φ` is a section and has finite slice span.

The statement is derived. In C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*,
Ann. Sci. ÉNS (4) 22 (1989), §II.1, pp. 643–644, global induction is realized by functions from
the maximal compact subgroup to the space of the cuspidal Levi representation, so that a section
is carried from one parameter to another by keeping its restriction to that subgroup. At the
opening of §III.1, pp. 649–650, the global intertwining operator is expressed through the local
operators at a finite set of places. This module combines the two: it writes the factorization of
`CuspidalPairEisensteinJointFactorization` (whose retained places are the finite places in `S`
together with all infinite places) through local data carried along in this way.

## Flat joint local sections

`HasJointBaseSections e₀ e₁ D Dd S φ` asks for `JointLocalSectionsStatement`
at parameter zero and at `h = blockSwapFiniteBase r t S g` for every `g`.
For a single `g`, `jointFlatSections_of_base` transports just the expansion
at its own `h` to every complex parameter. In particular the linear maps and
the initial vectors in the expansion can be chosen independently of `s`.

The conclusion of `jointFlatSections_of_base` at `g` is the expansion in
`jointFlatSections`: it gives `d : ℕ`, Shahidi source sections `f_fin j v` at the base
parameter `0` at the places `v ∈ S`, linear maps
`Λ_j : (⨂_{v ∈ S} PairSpace D Dd v) →ₗ[ℂ] PairFinite T (dualRealization T')` and induced `K`-finite
vectors `f_inf j i ∈ inducedKFinite (π i) (placeParameter r t 0)` such that for every `s`, all `y`
and all `g'`

`twisted φ s (ι_S(y) ι_∞(g') h) = (∏_{v ∈ S} dT_v(s)(y_v)) · (H^s(h) · Σ_j T_Θ^s(Λ_j(⊗_v eval_s(F_v^s f_fin j v)(y_v)) ⊗ (⊗_i F_i^s f_inf j i))(g'))`.

*Proof.* The input at `h` is the expansion at parameter zero.
By `twisted_zero` and `determinantTwist_zero` it reads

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
`f_inf` as in `jointFlatSections_of_base` (at the base parameters `0` and `placeParameter r t 0`) such that
for every `s`:

(i) the expansion of `jointFlatSections_of_base` holds at `s`; and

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

## Uniform factorization

`jointBlockSwapFlatFactorization_of_base` proves
`JointBlockSwapFlatFactorizationStatement r t e₀ e₁ D Dd S φ μS μ` under
`HasJointBaseSections e₀ e₁ D Dd S φ` and the remaining hypotheses of
`jointBlockSwapFlatFactorization`: the block models for `e₀ i` and `e₁ i`,
irreducibility and admissibility of `π i k`, and admissibility and
simplicity of the local factors at the places of `S`. The section and
finite slice span assumptions of `jointBlockSwapFlatFactorization` give
the base expansions by `jointLocalSections` at the points `h`, which
are trivial at the places of `S` and at the infinite places.

*Proof.*

1. *The bound.* `exists_shahidiSourceDomain_eq_top` gives `a_v` at each `v ∈ S` such that the
   convergence domain is the whole source space for `a_v < Re s`, and
   `isSlotIntegrable_cuspidalJoint` gives `c₁` such that `Θ` is slot integrable at
   `placeParameter r t s` for `c₁ < Re s` (both from `CuspidalPairEisensteinJointFactorization`).
   The bound is `a = Σ_{v ∈ S} |a_v| + |c₁|`, which does not depend on `g`.
2. *The data and (i).* For given `g`, `jointFlatSections_of_base` gives `d`, `f_fin`, `Λ`, `f_inf` and (i)
   for every `s`.
3. *(ii).* For `a < Re s` the flat shifts lie in the domain by step 1. The expansion (i) is an
   expansion of the form required by `blockSwapArchimedeanIntegral_eq_sum` of
   `CuspidalPairEisensteinJointFactorization`, with the source sections `F_v^s f_fin j v`, the
   linear maps `H^s(h) • Λ_j` and the induced vectors `F_i^s f_inf j i`; `sum_apply_smul_tmul`
   moves the scalar `H^s(h)` inside. That theorem, with the integrability of the joint kernel and
   the slot integrability of step 1, gives the integral, and `sum_apply_smul_tmul` moves `H^s(h)`
   back out of the sum.
