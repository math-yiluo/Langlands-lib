# Torus slices of the sections of the Kazhdan–Patterson Eisenstein series

The module `Langlands.Covering.KazhdanPatterson.KPSectionTorusSlice` relates the section average
`kpSectionAverage` to the torus average `kpTorusAverage` of
`Langlands.Covering.KazhdanPatterson.KPAdelicTorusInduction`. Kazhdan and Patterson
(*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.1, pp. 107–109) obtain the map
`f ↦ f_*` on the sections `𝓕₀(ω)` of their Eisenstein series from the Stone–von Neumann
comparison on the torus cover. They apply it, for each `g`, to the function `t ↦ f(t g)` on the
preimage of the torus. The torus slice of this module is that function, divided by
`δ_B^{1/2}(t)` so that its left transformation law involves the character alone, as in
`kpTorusInducedFunctions`. All declarations are in the namespace `Langlands.KazhdanPatterson`;
the module imports `Langlands.Covering.KazhdanPatterson.KPSectionAverageTorus`.

## Ideles of absolute value one

- `eventually_full_eq_one_of_val_fst_eq_one K` (theorem): every idele `x` near `1` whose
  archimedean component `x.val.1` is `1` has absolute value `IdeleAbsoluteValue.full K x = 1`.
  Under `ideleProductEquiv K`, the finite component of `x` lies, for `x` near `1`, in the open
  subgroup `IdeleAbsoluteValue.allIntegral K` of finite ideles that are units at every finite
  place, where the finite absolute value is `1`
  (`IdeleAbsoluteValue.finiteValue_eq_one_of_mem_allIntegral`); the archimedean factor is `1`.

## The modulus near the identity

Here `E` is a group with a homomorphism `p : E →* AdelicGL K r`, `K` a number field, and `H` is a
subgroup of the preimage `borelTorusPreimage p` of the diagonal torus.

- `coe_borelTorusEntries` (theorem): the entry `borelTorusEntries hH h i`, as an adele, is the
  diagonal entry `(p h) i i`.
- `borelTorusEntries_one` (theorem): the entries at the identity are `1`.
- `eventually_borelHalfModulus_eq_one` (theorem): when `E` is a topological space and `p` is
  continuous, every `h ∈ H` near the identity whose image has trivial archimedean component
  (`AdelicGL.infinite K r (p h) = 1`) satisfies `δ_B^{1/2}(h) = 1`. The entries of `p h` depend
  continuously on `h` (`continuous_borelTorusEntries`), their archimedean components are `1`, so
  each has absolute value `1` by the previous theorem, and `δ_B^{1/2}(h) = ∏_i |t_i|^{ρ_i}`
  (`borelHalfModulus_of_map_eq_diagonal`).

## The slice

For a subgroup `T` of `E` contained in the preimage `borelPreimage p` of the Borel subgroup
(`hT`), a function `f : E → ℂ` and `g ∈ E`:

- `kpSectionTorusSlice p T hT f g` is the function `t ↦ δ_B^{1/2}(t)⁻¹ f(t g)` on `T`;
  `kpSectionTorusSlice_apply` states the formula.
- `borelHalfModulus_subgroup_mul` (theorem): `δ_B^{1/2}(x y) = δ_B^{1/2}(x) δ_B^{1/2}(y)` for
  `x, y ∈ T`, written for the elements of `T`.
- `kpSectionTorusSlice_mul_right` (theorem): the right translate of the slice at `g` by `x ∈ T`
  is `δ_B^{1/2}(x)⁻¹` times the slice at `x g`.

For a subgroup `H ≤ T` (`hH`), a subgroup `S`, a character `χ` of `H` and a measure `μ` on
`H ⧸ S.subgroupOf H`:

- `kpTorusAverageIntegrand_kpSectionTorusSlice` (theorem): the integrand of the torus average of
  the slice at `g`, evaluated at `x ∈ T`, is `δ_B^{1/2}(x)⁻¹` times the integrand of the section
  average at `x g`; `kpTorusAverageIntegrand_kpSectionTorusSlice_one` is the case `x = 1`, an
  equality of functions on the quotient.
- `kpTorusAverage_kpSectionTorusSlice` (theorem): the torus average of the slice at `g`,
  evaluated at `x`, is `δ_B^{1/2}(x)⁻¹ kpSectionAverage p H S _ χ μ f (x g)`. The integrands
  agree up to the constant factor, which leaves the integral by `integral_const_mul`.
- `kpSectionAverage_eq_kpTorusAverage` (theorem): the section average of `f` at `g` is the torus
  average at the identity of the slice at `g`.

## Slices of induced functions

- `kpSectionTorusSlice_mul_left` gives the character transformation law of a slice when the
  original function transforms by the character times the half-modulus.
- `kpSectionTorusSlice_eventually_rightInvariant` applies the finite-level argument to an entire
  family. At fixed \(g\), pull the common level neighbourhood back along \(y \mapsto g^{-1}yg\)
  and intersect with the neighbourhood on which the half-modulus is trivial on elements with
  trivial archimedean projection. Each slice is invariant under the resulting elements.
- `kpSectionTorusSlice_mem_kpTorusInducedFunctions` (theorem): let `E` be a topological group,
  `p` continuous, `T` contained in the preimages of the diagonal torus and of the Borel subgroup,
  `M ≤ T` a subgroup and `χ` a character of `M`. If `f` is continuous, of finite level
  (`HasFiniteLevel p f`) and satisfies `f(m e) = χ(m) δ_B^{1/2}(m) f(e)` for `m ∈ M`
  (`kpSectionFactor`), then every slice of `f` lies in `kpTorusInducedFunctions p T M hM χ`.
  - Continuity: `δ_B^{1/2}` is continuous and nonvanishing on `T`
    (`continuous_borelHalfModulus_of_le_borelTorusPreimage`).
  - Finite level: for `y ∈ T` near the identity with trivial archimedean image, `g⁻¹ y g` is near
    the identity with trivial archimedean image, so `f(x y g) = f((x g)(g⁻¹ y g)) = f(x g)`,
    and `δ_B^{1/2}(y) = 1` by `eventually_borelHalfModulus_eq_one`.
  - Transformation law: `δ_B^{1/2}(m x)⁻¹ f(m x g) = χ(m) δ_B^{1/2}(x)⁻¹ f(x g)`.

With `M = H*_k H̃_{n,𝔸} Z̃_𝔸` and the law `kpEisensteinSections_mul_of_mem_rational`, the theorem
applies to the sections `f ∈ 𝓕₀(ω)` and the extension `ω₀`. With `M = H̃_{*,𝔸}`, it applies to
the functions induced from a quasicharacter `ω'` of `H̃_{*,𝔸}`.
