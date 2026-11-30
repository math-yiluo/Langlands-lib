# Proof of the wall shift of intertwining operators

Module `Langlands.Global.AdelicStandardIntertwiningWallShiftProof`. The theorem
`Langlands.Global.standardIntertwiningWallShift` proves
`Langlands.Global.StandardIntertwiningWallShiftStatement` (module
`Langlands.Global.AdelicStandardIntertwiningWallShiftStatement`), with its hypotheses unchanged.

## The statement

For standard indices `S`, `S₂`, a Weyl conjugation `(ws, cs)` from `P_S` to `P_{S₂}` and a
simple root `α ∉ S`, suppose that the parameter map `s` of `(ws, cs)` fixes every
`μ ∈ 𝔞_S^*` with `⟨μ, α^∨⟩ = 0` (both sides read in `𝔞_0^*` through `restrictToTorus`). Then
for every compact subgroup `K` of `G(𝔸)` with `P_S(𝔸)K = P_{S₂}(𝔸)K = G(𝔸)` (the hypotheses
`IsIwasawaCompact` for `P_S` and `P_{S₂}`, which include compactness of `K`), every left
`U_S(𝔸)M_S(F)`-invariant `φ`, all `μ` and all `δ ∈ 𝔞_{S,ℂ}^*` with `⟨δ, α^∨⟩ = 0`,
`M(s, μ + δ)φ = M(s, μ)φ`.

## Source and provenance

This is the rank-one case of J. Arthur, *On a family of distributions obtained from Eisenstein
series II: Explicit formulas*, Amer. J. Math. 104 (1982), §1, p.1293
(`arthur-1982-eisenstein-distributions-II`). For a Levi subgroup `L` and `s` fixing `𝔞_L`
pointwise, Arthur's (1.3) identifies the restriction of `M(s, λ)` with an operator of `L`, so
it depends only on the projection of the complex parameter `λ` onto `(𝔞_M^L)^*_ℂ`. Here
`L = M_{S ∪ {α}}`, and the condition on the complex parameter `δ` says that its torus image lies
in `𝔞_{S ∪ {α},ℂ}^*`; equivalently, `δ` is the restriction of a complex parameter of
`P_{S ∪ {α}}` (step 7 below).

The Lean proof follows the same idea and computes in the Library's normalization. There
`M(s, λ)` integrates over a quotient of `U_{S₂}(𝔸)`. A rational representative of `s` in
`M_{S ∪ {α}}(F)` lies in `P_{S ∪ {α}}(F)` and the integration variable lies in
`U_{S₂}(𝔸) ⊆ P_{S ∪ {α}}(𝔸)`, so the height power of a parameter of `P_{S ∪ {α}}` is unchanged
along the integral and cancels against the normalization. The Library lemma
`IsIwasawaCompact.intertwiningOperator_add_parameterRestrict` (module
`Langlands.Global.AdelicIntertwiningParameterShift`) is this computation. The fact that
a wall-fixing `s` lies in the Weyl group of `M_{S ∪ {α}}` and the inclusion `S₂ ⊆ S ∪ {α}` are
derived here; they are not taken from the source.

## Helper lemmas (namespace `Langlands.Global.WallShift`)

- `restrictReal_comp_apply`: restriction of real characters along `g ≫ f` is restriction along
  `f`, then along `g`.
- `eq_complexify_add_I_smul`, `parameterRestrict_complexify`: a complex parameter is
  `complexify(Re ν) + i · complexify(Im ν)`, and restriction commutes with complexification.
- `realParameterPairing_realPart`, `realParameterPairing_imPart`: the real pairing of `Re ν`
  (resp. `Im ν`) with `H` is the real (resp. imaginary) part of the complex pairing of `ν`
  with `H`.
- `exists_restrictReal_of_mem_range`: for standard indices `J ≤ L` of a family with inclusion
  `e : P_J → P_L`, a real parameter `x` of `P_J` whose restriction to the torus lies in the
  image of the real parameters of `P_L` is `y|_{P_J}` for some `y`. The proof uses injectivity of
  the torus restriction for `P_J` (`torusRestrictReal_injective`) and `torus_comp_factor`.
- `realWeylParameter_comp_innerIso_inv`: replacing `c` by `c ∘ Int(z)⁻¹` for a rational point `z`
  of the source Levi does not change the real parameter map. This is the real analogue of
  `weylParameter_comp_innerIso_inv`; characters of `M` are invariant under inner automorphisms.
- `torusRestrictReal_realWeylParameter`: for a Weyl conjugation `(W, C)` from `P_I` to `P_K`
  with `W` normalizing the maximal split torus, and a retraction `π` of `l_K`, restriction to the
  torus carries `realWeylParameter l_I C π x` to the Weyl translate `[W] · (x|_T)`. The proof is
  the computation `torus_K ≫ C ≫ l_I = σ⁻¹ ≫ torus_I ≫ l_I` of `torus_comp_weylConjugation`.

## The core lemma `WallShift.intertwiningOperator_add_of_wall`

The lemma is stated for a standard parabolic family `fam`, indices `I`, `I₂` and
`L` with `L = I ∪ {α}`, and reflection data `D` such that the torus image of the real parameters
of every `P_J` is the coroot annihilator of `J` (`hrange`). It also takes a real parameter `y₀` of
`P_L` with `⟨y₀|_T, β^∨⟩ > 0` for every simple `β ∉ L`. Only the Iwasawa hypotheses for `P_I` and
`P_{I₂}` are used. The steps are:

1. *Inclusion.* `e : P_I → P_L` is the factorization through `P_L` (`le_iff_range_le`,
   `SubgroupFunctor.rangeFactor`).
2. *The regular point.* `x₀ = y₀|_T` lies in the coroot annihilator of `L`, so
   `⟨x₀, α^∨⟩ = 0`, and `x₀ = μ₀|_T` for `μ₀ = y₀|_{P_I}`. The hypothesis on `s` gives
   `(s μ₀)|_T = x₀`.
3. *`I₂ ⊆ L`.* Since `(s μ₀)|_T = x₀`, the point `x₀` lies in the coroot annihilator of `I₂`. A
   simple root `β ∈ I₂ ∖ L` would give `⟨x₀, β^∨⟩ = 0`, against the regularity of `y₀`.
4. *`s` lies in the Weyl group of `M_L`.* `exists_normalizerPoints_mul_levi` gives `z₀ ∈ M_I(F)`
   with `n₀ = ws z₀` normalizing the torus, and `(n₀, cs ∘ Int(z₀)⁻¹)` is a Weyl conjugation
   (`IsWeylConjugation.mul_right_levi`). By `torusRestrictReal_realWeylParameter` and
   `realWeylParameter_comp_innerIso_inv`, `[n₀] x₀ = (s μ₀)|_T = x₀`. Since `x₀` pairs to zero with
   the coroots of `L` and positively with the other simple coroots, the displacement criterion
   `ParabolicRootPresentation.restrict_displacement_eq_zero_iff` (module
   `Langlands.GroupScheme.Rational.ParabolicStrictWeylDisplacement`) gives
   `[n₀] ∈ standardRelativeWeylGroup L`.
5. *A representative in `M_L(F)`.* `mem_standardRelativeWeylGroup_iff` gives a normalizer point
   `m ∈ M_L(F)` with `[m] = [n₀]`. Then `n₀⁻¹ m` centralizes the torus and lies in `M_I(F)`
   (`centralizerPoints_le_levi`), so `m = ws z` for a rational point `z` of `M_I`.
6. *Change of representative.* `intertwiningRightLeviRepresentative` gives
   `M(ws, cs) φ = M(ws z, cs ∘ Int(z)⁻¹) φ` at every parameter, because `φ` is left
   `U_I(𝔸)M_I(F)`-invariant.
7. *Lifting `δ`.* The real and imaginary parts of `δ` pair to zero with `α^∨`. Their torus
   restrictions then lie in the coroot annihilator of `I` and vanish on `α^∨`, so they lie in that
   of `L`. By `exists_restrictReal_of_mem_range` they are restrictions `y₁|_{P_I}`, `y₂|_{P_I}`,
   and `δ = δ_L|_{P_I}` for `δ_L = complexify y₁ + i · complexify y₂`.
8. *Invariance.* With `P_{I₂} → P_L` from step 3 and `IsIwasawaCompact` for `P_L` from that for
   `P_I` (`IsIwasawaCompact.of_comp`), `IsIwasawaCompact.intertwiningOperator_add_parameterRestrict`
   for the representative `ws z ∈ M_L(F) ⊆ P_L(F)` gives
   `M(ws z, μ + δ_L|_{P_I}) φ = M(ws z, μ) φ`. Step 6 transports this back to `(ws, cs)`.

## The theorem `standardIntertwiningWallShift`

The core lemma is applied to `fam = StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν`. Its
parabolic subgroups, Levi subgroups and maps are definitionally `Standard.parabolicScheme`,
`Standard.leviScheme` and so on. The indices are `I = S`, `I₂ = S₂`, `L = S ∪ {α}`.
`restrictToTorus` agrees with `fam.torusRestrictReal` (both restrict along `T → M_J → P_J`). The
hypothesis `hrange` holds by `ArthurParabolicSpaces.parabolicSpacesComparison` for the given `D`.
The regular parameter is the real part of `exists_standardRegularParameter` for `S ∪ {α}` at
threshold `0`, with the Levi retraction `leviRetraction`. The coroot `corootVector D β` of a
relative root is `1 ⊗ D.coroot β`. The vanishing of `⟨Re δ, α^∨⟩` and `⟨Im δ, α^∨⟩` follows from
the hypothesis `⟨δ, α^∨⟩ = 0` through `realParameterPairing_toCharacterDual`.

## Scope

The proof is unconditional: it uses only proved Library results, and the axioms are `propext`,
`Classical.choice` and `Quot.sound`. It holds at every parameter, with no regularity condition,
and for every compact subgroup `K` of `G(𝔸)` with `P_S(𝔸)K = P_{S₂}(𝔸)K = G(𝔸)`; it does not
assume Iwasawa decompositions for other standard parabolic subgroups. The hypothesis
`IsIwasawaCompact` for `P_{S ∪ {α}}` used in step 8 is derived from that for `P_S`, compactness
of `K` included.
