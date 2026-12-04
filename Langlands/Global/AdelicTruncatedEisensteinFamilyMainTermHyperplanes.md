# Exceptional hyperplanes of the main-term splitting

`mainTermHyperplane_closed_dense` proves
`LocalTruncatedEisensteinFamilyMainTermHyperplanesStatement`. For
`λ = iμ` and `λ' = iμ'` each denominator factor at zero twist is
the imaginary unit times a real linear function of `(μ, μ')`. The proof
constructs a pair with equal central components on which this function takes
the value `1`. The zero set consequently has closed trace and dense
complement on the equal-center locus.

In E. Lapid, *On Arthur's asymptotic inner product formula of truncated
Eisenstein series*, Clay Math. Proc. 13 (2011), §7 (printed p. 324), the
summand of `J_1(T, ω)` indexed by `Q`, `w`, `w'` is an integral over `K`
times a cone factor. In the Library's sesquilinear convention the cone
factor is
`vol(𝔞_Q^G / L_Q) e^{⟨wλ + w'λ̄' + ω, T_Q⟩} / ∏_{α ∈ Δ_Q} ⟨wλ + w'λ̄' + ω, α^∨⟩`.
The denominator comes from integrating in `H_Q` over a cone, as in the
regularized integrals of §5.1 (printed p. 319). The factors treated here are
those at zero twist, `⟨wλ + w'λ̄', α^∨⟩`.

Lapid takes `(λ, λ') ∈ i(𝔞_P^G)^* × i(𝔞_{P'}^G)^*` (Proposition 1, printed
p. 313), so both central components are zero. The equal-center locus of the
Library's statement also contains pairs with a common nonzero central
component, and is thus an extension of Lapid's parameter domain.

## Notation

Let `G` be connected reductive over the number field `F`, `i : T → G` a maximal split torus,
`ν` a generic cocharacter, `D` the relative root reflection data and
`Δ_0 = simpleRelativeRoots i ν`. For `S ⊆ Δ_0` let `P_S = Standard.parabolicScheme i ν S` and
let `l_S = Standard.leviToParabolic i ν S` be the inclusion of its Levi. `V T` is the real
cocharacter space and `Vstar T` its dual.

- `relativeRootSpanReal i ⊆ Vstar T` is the real span of the relative roots. Two parameters
  whose restrictions to `T` differ by an element of it have equal components in `𝔞_G^*`.
- `restrictToTorus F i ν J` restricts a real parameter of `P_J` to `Vstar T`.
- `corootVector D α` is the coroot `α^∨ ∈ V T` and
  `ArthurRelative.levelProjection hG hi ν D SQ X` is the projection `X_{SQ}` of `X` to
  `𝔞_{SQ}` along the coroots of `SQ`. For `α ∈ Δ_0 ∖ SQ` the vector `(α^∨)_{SQ}` is the coroot
  attached to the simple root of `A_Q` that `α` restricts to (Lapid's `α^∨`, `α ∈ Δ_Q`).
- `toCharacterDual F i ν S` sends `X ∈ V T` to `X_S`, viewed as a linear form on the real
  parameters of `P_S`. The pairings are `realParameterPairing` and `complexParameterPairing`.
- For a Weyl conjugation `(w, c)` from `P_J` to `P_S`, `realWeylParameter l_J c π` and
  `weylParameter l_J c π` transport real and complex parameters of `P_J` to `P_S`, and
  `imaginaryParameter F P μ = iμ`.

## Results

### Topology

- `closed_dense_compl_union` combines two sets with closed traces and dense complements
  on `Y`. The new trace is the union of the two closed traces. For density, given `x ∈ Y` and an open
  neighbourhood `o` of `x`, choose `y ∈ o ∩ Y ∖ Z₁`. The set `o ∖ (Y ∩ Z₁)` is an open
  neighbourhood of `y`, so it meets `Y ∖ Z₂` in a point that avoids `Z₁ ∪ Z₂`.
- `subset_closure_diff_biUnion` handles a finite set `s` of indices. If every `Y ∩ Z k` is closed
  and every `Y ∖ Z k` is dense in `Y`, the set `Y ∩ ⋃_{k ∈ s} Z k` is closed and
  `Y ∖ ⋃_{k ∈ s} Z k` is dense in `Y`. The proof is by induction on `s`, using
  `closed_dense_compl_union` in the step.
- `subset_closure_diff_iUnion` applies the finite-set result to a union over a finite index type.
- `closed_dense_compl_preimage_on` pulls an open dense set `U` back by a continuous coordinate
  map `f`. If `Y` is closed and the restriction of `f` to `Y` is an open map, the inverse image
  of `U` meets `Y` in a dense set with closed complement in `Y`. Openness makes the image of
  any nonempty open subset of `Y` meet `U`. Continuity gives the closed complementary trace.

### The equal-center locus

`mainTermEqualCentre_projections` proves that the locus `Y` of equal central components is
closed in product coordinates and that both projections from it are open. The locus is the
inverse image of the real root span under the difference of the two torus restrictions, hence
a finite-dimensional submodule. To lift a parameter from one factor to a point of `Y`, use
`relativeCharacterRootComplement` to write its restriction to `T` as a root-span contribution
plus the restriction of a real character of `G`. Restrict this character of `G` to the other
parabolic to get a parameter with the same central component. The two projections are thus
surjective real-linear maps in finite dimensions and are open by
`IsModuleTopology.isOpenMap_of_surjective`. Combined with `closed_dense_compl_preimage_on`,
this gives density on `Y` for the one-sided domains of the relative continuations.

### Kernels of linear forms

`subset_closure_diff_ker` takes a closed submodule `Y` of a real topological vector space
and a continuous real linear form `L` with `L y₀ ≠ 0` for some `y₀ ∈ Y`. Then
`Y ∩ {L = 0}` is closed and `Y ∖ {L = 0}` is dense in `Y`. A point `x ∈ Y` with `L x = 0` is
the limit as `t → 0`, `t ≠ 0`, of `x + t y₀ ∈ Y`, and `L (x + t y₀) = t L y₀ ≠ 0`.

### A parameter off each hyperplane

- `realWeylParameter_bijective` obtains a source retraction from
  `IsRationalLeviSubgroup.exists_unipotentRadical_retraction`. With this and the given target
  retraction, `IsWeylConjugation.exists_realWeylParameter_linearEquiv` identifies the real
  Weyl map of `(w, c)` with a linear equivalence.
- `exists_realParameter_pairing_levelProjection_coroot` takes a Weyl conjugation `(w, c)`
  from `P_J` to `P_S` with `J ⊆ Δ_0`, `S ⊆ SQ ⊆ Δ_0`, and `α ∈ Δ_0 ∖ SQ`. Some real
  parameter `μ` of `P_J` with `μ|_T ∈ relativeRootSpanReal i` satisfies
  `⟨wμ, ((α^∨)_{SQ})_S⟩ = 1`.
  The proof takes `y = Idempotence.fundamentalWeight hG hi hν D ⟨α, hα⟩`.
  By `Idempotence.pair_fundamentalWeight`, its pairing is the linear form
  `ϖ_α = ArthurRelative.weight hG hi ν D Δ_0 α`. Since `α ∉ S`, `ϖ_α` vanishes on
  the coroots of `S` by `ArthurRelative.weight_coroot`.
  `standardLeviCharacterAnnihilator` then realizes `y` by restriction from a real Levi
  character parameter, which pulls back to `P_S` along `π`. Surjectivity of
  `realWeylParameter` gives a preimage `μ` of this parameter on `P_J`.

  `Idempotence.isRealFundamentalWeight` puts `y` in the real root span.
  `restrictToTorus_realWeylParameter_sub_mem` puts `y − μ|_T` in the same span, so
  `μ|_T` belongs to it. `realParameterPairing_toCharacterDual` identifies the
  desired value with `ϖ_α((α^∨)_{SQ})`.
  `ArthurTruncation.weight_levelProjection_outside` gives `ϖ_α(α^∨)` and
  `ArthurRelative.weight_coroot` evaluates it to `1`.

### The hyperplanes

The proof rewrites the projected coroot pairing as `i L(x, x')` by
`weylParameter_imaginaryParameter` and `complexParameterPairing_imaginaryParameter`, where
`L(x, x') = ⟨w e(x), ((α^∨)_{SQ})_S⟩ − ⟨w' e'(x'), ((α^∨)_{SQ})_{S'}⟩`.
The real linear form `L` is continuous on the finite-dimensional product coordinate space.
The equal-center locus `Y` is a submodule of that space, hence closed.
With `μ` as constructed above, `(e⁻¹ μ, 0)` lies in `Y` and has `L = 1`.
Linearity of the second parameter map makes its contribution zero at that point,
so any second morphisms `c'` and `π'` suffice. The zero set of the original
pairing is `{L = 0}`, and the conclusion follows from `subset_closure_diff_ker`.

## Use

For the main-term splitting, take the union of the zero sets over all
summand indices and their projected simple coroots. The union has closed
trace and dense complement on the equal-center locus by
`subset_closure_diff_iUnion`. It can be joined to the other exceptional sets
with closed trace and dense complement on that locus. Outside the union,
every factor of `∏_{α ∈ Δ_Q} ⟨wλ + w'λ̄', α^∨⟩` is nonzero, as required for
the regularized truncated inner product at zero twist (Lapid, §5, printed
pp. 319–320, and §7, printed p. 324).
