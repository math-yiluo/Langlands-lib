# Volumes of the parahoric subgroups of `GL_m(D)`

Let `K` be a nonarchimedean local field with residue field of order `q`, `D` a central division
algebra over `K` of reduced degree `d` whose residue field `k_D` has `Q` elements, and
`e : B ≃ₐ[K] M_m(D)` a central simple `K`-algebra, so that `B` has reduced degree `n = m d`. Fix a
unitary additive character `ψ` of `K` with conductor exponent `c` (`additiveConductorExp ψ`), let
`μ_B` be the self-dual measure of `(x, y) ↦ ψ(Trd(x y))` on `B` (`reducedTraceSelfDualMeasure`)
and `μ_G` the Haar measure on `Bˣ` induced by it (`reducedTraceUnitHaar`). For a nonempty
`t ⊆ {0, …, m-1}` let `P_t ⊆ GL_m(D)` be the subgroup fixing each lattice `Λ_s`, `s ∈ t` (the
parahoric subgroup `parahoricUnits`), and write `[g] = ∏_{k=1}^{g} (Q^k - 1)` (`unnormalizedQFactorial`).

The module proves

  `μ_G(P_t) = μ_B(e⁻¹ M_m(𝔭_D)) · Q^{m(m-1)/2} · ∏_{s ∈ t} [gap_t(s)]`,

where `gap_t(s)` is the cyclic gap of `t` at `s` (`cyclicGap`), and, using the cyclic gap identity
`Langlands.Combinatorics.cyclicGapIdentity`,

  `(1/n) ∑_t (-1)^{|t|-1} / μ_G(P_t) = (-1)^{m-1} · q^{n(n+1)/2} √(q^{-c n²}) / (n (q^n - 1))`.

The right side is `(-1)^{m-1}` times a constant depending only on `q`, `c` and `n`. These are the
volume computations behind the value at `0` of the Lie-algebra Euler–Poincaré function of
`Langlands.HarmonicAnalysis.EulerPoincare.EulerPoincareFunction` on the Lie algebra of the inner
form `Bˣ` of `GL_n`: that function is the sum over `t` of the indicator of the parahoric order
`𝔄_t` with the exact coefficient `(-1)^{|t|-1} / (n · μ_G(P_t))`. It is an analogue of the group
Euler–Poincaré function of R. Kottwitz, *Tamagawa numbers*, Ann. of Math. 127 (1988), §2, printed
pp. 634–635, whose terms use the full facet stabilizers and their orientation characters instead. The proofs use the explicit description of `P_t` by reduction modulo `𝔭_D` rather than the
Bruhat–Tits building.

## Statements

All declarations are in the namespace `Langlands.HarmonicAnalysis.EulerPoincare`. The measure
statements take a group isomorphism `φ : Bˣ ≃* GL_m(D)` that is continuous and satisfies
`φ g = e g` on the underlying matrices (`hφ`, `hφe`).

### Residue fields and the reduction of `P_t`

- `natCard_residue K D`: `Nat.card (residue K D) = Nat.card 𝓀[K] ^ reducedDegree K D`, that is,
  `Q = q^d`.
- `one_le_natCard_residue`, `one_lt_natCard_residue`: `1 ≤ Q` and `1 < Q`.
- `residuePattern_image_natCast h0`: for `t : Finset ℕ` with `0 ∈ t`, the set
  `residuePattern K D m t` (with `t` viewed in `ℤ`: the invertible residue matrices vanishing at
  `(a, b)` whenever `b + s < m ≤ a + s` for some `s ∈ t`) equals the set of invertible matrices
  whose column `b` vanishes in the rows `a ≥ m - blockStart m t b`. When moreover
  `t ⊆ range m`, this is the reduction of `P_t` (`exists_mem_parahoricUnits_iff`).
- `ncard_residuePattern_image_natCast h0 ht`: for `0 ∈ t ⊆ range m`, this set has
  `Q^{m(m-1)/2} · ∏_{s ∈ t} [gap_t(s)]` elements (as a real number).

### Volumes

- `distribHaarChar_eq_one_of_mem K hHo hC hHC hg`: if a subgroup `H` of `Bˣ` is open and its image
  in `B` lies in a compact set, then `distribHaarChar B g = 1` for every `g ∈ H`: left
  multiplication by `g` preserves the additive Haar measure of `B`.
- `image_val_preimage_parahoricUnits e φ hφe ht h0`: for `0 ∈ t ⊆ {0, …, m-1}` (in `ℤ`), the image
  in `B` of `φ⁻¹(P_t)` is `e⁻¹ M_m(𝒪_D) ∩ {x | matResidue K D m 0 (e x) ∈ residuePattern K D m t}`.
- `reducedTraceUnitHaar_preimage_parahoricUnits_of_zero_mem ψ e φ hφ hφe ht h0`: for
  `0 ∈ t ⊆ {0, …, m-1}`, `μ_G(φ⁻¹(P_t)) = #residuePattern(t) · μ_B(e⁻¹ M_m(𝔭_D))` (in `ℝ≥0∞`).
- `measureReal_preimage_parahoricUnits ψ e φ hφ hφe htne ht`: for a nonempty `t ⊆ range m` in `ℕ`,
  `μ_G.real(φ⁻¹(P_t)) = μ_B.real(e⁻¹ M_m(𝔭_D)) · (Q^{m(m-1)/2} · ∏_{s ∈ t} [gap_t(s)])`, where `P_t`
  is formed with the image of `t` in `ℤ`.
- `cyclicTypes_eq_image`: `cyclicTypes m`, the nonempty subsets of `{0, …, m-1}` in `ℤ`, is the image
  of the nonempty subsets of `range m` under `Finset.image Nat.cast`.
- `sum_cyclicTypes_div_measureReal ψ e φ hφ hφe hm`: for `m > 0`,
  `∑_{T ∈ cyclicTypes m} (-1)^{|T|-1} / μ_G.real(φ⁻¹(P_T)) =
  (-1)^{m-1} / (μ_B.real(e⁻¹ M_m(𝔭_D)) · Q^{m(m-1)/2} · (Q^m - 1))`.

### The value at zero

- `eulerPoincareConstant q c n`: the real number `q^{n(n+1)/2} · √(q^{-c n²}) / (n (q^n - 1))`.
- `eulerPoincareConstant_ne_zero hq c hn`: it is nonzero for `q > 1` and `n > 0`.
- `eulerPoincareConstant_zero q n`: for `c = 0` it is `q^{n(n+1)/2} / (n (q^n - 1))`.
- `mul_pow_mul_sqrt_eq hx hm c hV hsq`: for `x > 0`, `m > 0` and `V ≥ 0` with
  `V² = (x^d)^{m² (c d + 1 - d)}` (integer exponent),
  `V · (x^d)^{m(m-1)/2} · (x^{n(n+1)/2} · √(x^{-c n²})) = (x^d)^{m²}` for `n = m d`.
- `sum_cyclicTypes_div_measureReal_div ψ e φ hφ hφe hm`: for `m > 0`,
  `(∑_{T ∈ cyclicTypes m} (-1)^{|T|-1} / μ_G.real(φ⁻¹(P_T))) / (m d) =
  (-1)^{m-1} · eulerPoincareConstant q c (m d)`.

## Proofs

`natCard_residue` combines `Module.natCard_eq_pow_finrank` for the residue field `k_D` as a vector
space over `𝓀[K]` (with the field and algebra structures `localDivisionResidueField` and
`localDivisionResidueAlgebra`) with `localDivisionResidue_finrank_eq_reducedDegree`.

`residuePattern_image_natCast` is `exists_mem_iff_sub_blockStart_le` applied entrywise. The
count `ncard_residuePattern_image_natCast` applies `natCard_isUnit_matrix_of_column_support` to the
monotone function `b ↦ m - blockStart m t b` (monotone by `blockStart_antitone`), which gives
`∏_{b < m} (Q^{m - blockStart b} - Q^b)` in `ℕ`; the subtractions are cast to `ℝ` using
`blockStart b + b < m`, and `prod_pow_sub_blockStart` regroups the product.

For `distribHaarChar_eq_one_of_mem`, let `S` be the image of `H` in `B`. It is open (the unit
group is an open subspace, `BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal`), nonempty and of
finite Haar measure (it lies in a compact set), and `g • S = S` because `H` is a subgroup. Hence
`distribHaarChar_eq_of_measure_smul_eq_mul` applies to the regular Haar measure `Measure.addHaar`.

`image_val_preimage_parahoricUnits` is `exists_mem_parahoricUnits_iff` transported along `φ` and
`e`. For `reducedTraceUnitHaar_preimage_parahoricUnits_of_zero_mem`, `H = φ⁻¹(P_t)` is an open
subgroup (`isOpen_parahoricUnits`) whose image lies in the compact set `e⁻¹ M_m(𝒪_D)`
(`isCompact_algLattice`), so the density `distribHaarChar⁻¹` of `μ_G` (`reducedTraceUnitHaar_eq`)
is `1` on `H`. Thus `μ_G(H)` is the measure of `H` for the pullback of `μ_B` along the measurable
embedding `Units.val`, which is `μ_B` of the image of `H`. By `image_val_preimage_parahoricUnits`
this image is the set of `x ∈ e⁻¹ M_m(𝒪_D)` with reduction in `residuePattern t`, and
`measure_algLattice_inter_preimage` (with `j = 0`) gives `#residuePattern(t) · μ_B(e⁻¹ M_m(𝔭_D))`.

For a general nonempty `t ⊆ range m`, let `t₀` be its least element and `t' = {s - t₀ : s ∈ t}`, so
`0 ∈ t'` and `t = t' + t₀`. By `mem_parahoricUnits_image_add`, `g ∈ P_t` iff
`Π^{-t₀} g Π^{t₀} ∈ P_{t'}` with `Π = shift K D m`. Writing `c = φ⁻¹(Π^{t₀})`, the set `φ⁻¹(P_t)`
is the preimage of `φ⁻¹(P_{t'})` under `g ↦ c⁻¹ g c`, which has the same `μ_G`-measure since
`μ_G` is left and right invariant (`reducedTraceUnitHaar_isHaarMeasure`,
`reducedTraceUnitHaar_isMulRightInvariant`; `measure_preimage_mul`,
`measure_preimage_mul_right`). The case `0 ∈ t'` and the count apply to `t'`, and the cyclic gaps
are unchanged by the translation (`CyclicGapIdentity.cyclicGap_image_add` with
`Finset.prod_image`).

`cyclicTypes_eq_image` is proved elementwise, using `Int.toNat` to go back from `ℤ` to `ℕ`. In
`sum_cyclicTypes_div_measureReal` the sum is reindexed by `Finset.sum_image` (the map
`Finset.image Nat.cast` is injective), each term is rewritten by
`measureReal_preimage_parahoricUnits` (the cardinality of `t` is unchanged by
`Finset.card_image_of_injective`), and `cyclicGapIdentity` evaluates
`∑_t (-1)^{|t|-1} ∏_{s ∈ t} [gap_t(s)]^{-1} = (-1)^{m-1} / (Q^m - 1)`.

`mul_pow_mul_sqrt_eq` compares squares (`pow_left_inj₀`, both sides being nonnegative): after
`Real.sq_sqrt`, the evenness of `m(m-1)` and `n(n+1)` (`Nat.even_mul_pred_self`,
`Nat.even_mul_succ_self`) and conversion to integer powers of `x`, it reduces to the exponent
identity `d m²(c d + 1 - d) + d m(m-1) + n(n+1) - c n² = 2 d m²` for `n = m d`, checked by `ring`.

In `sum_cyclicTypes_div_measureReal_div`, write `V_j = μ_B.real(e⁻¹ M_m(𝔭_D^j))`. Then
`V_0 = Q^{m²} V_1` (`measure_algLattice_eq_card_mul`), `V_0² = Q^{m²(c d + 1 - d)}`
(`measureReal_algLattice_zero_sq`) and `Q = q^d` with `q > 1` and `d > 0` (both forced by
`Q > 1`). `mul_pow_mul_sqrt_eq` with `x = q` gives
`q^{n(n+1)/2} √(q^{-c n²}) = Q^{m²} / (V_0 Q^{m(m-1)/2})`; substituting this, `V_1 = V_0 / Q^{m²}` and
`Q^m = q^n` into `sum_cyclicTypes_div_measureReal` gives the claim after `field_simp`.
