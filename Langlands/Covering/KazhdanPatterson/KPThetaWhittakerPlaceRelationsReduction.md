# The relations `(*)` from the separation of cosets and the kernel sections

The module `Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceRelationsReduction` proves
that the separation of the cosets by the Jacquet integrals over `G̃_𝔸(S)`
(`KPPlaceSetWhittakerSeparationStatement`, Lemma I.3.1 of Kazhdan and Patterson, *Metaplectic
forms*, in global form) and the vanishing of the residues of pure tensors with a local factor in the
kernel of the long intertwining integral (`KPThetaPlaceKernelSectionsStatement`, §II.2, p. 118,
with Theorem II.2.1) imply the relations `(*)` of p. 119 at an added place
(`KPThetaWhittakerPlaceRelationsStatement`). It proves none of the three statements. The argument
is the one Kazhdan and Patterson indicate on pp. 118–119: the Whittaker functional of the residue
factors through the long intertwining operator, and its expansion in the coefficient functions
isolates the sum of the relations by the separation of the cosets.

The notation is that of `KPThetaWhittakerPlaceRelationsStatement.md`,
`KPThetaPlaceKernelSectionsStatement.md` and `KPThetaWhittakerPlaceSplittingProof.md`. In
particular `Λ_S(y, f) = kpPlaceSetWhittakerIntegral U μ ψ (kpPlaceSetCover D S) f y` is the Jacquet
integral of `f` over the part of the big cell at `S`, `ι_p = D.localEmbedding p`, and
`J_p(φ) = kpLocalJacquetIntegral D hA p μ_p ψ_p φ` with `ψ_p = ψ ∘ kpAdeleSingle p`.

## Results

- `borelWhittakerCoefficient_zero_fun`: `borelWhittakerCoefficient U ψ 0 = 0`; each block average
  of the zero function is zero.
- `kpPlaceSetWhittakerIntegral_insert_eq_mul_of_update`: the splitting of
  `kpPlaceSetWhittakerIntegral_insert_eq_mul` (module `KPThetaWhittakerPlaceSplittingProof`) with a
  general factor at the added place. Let `p` be a finite place in `kpNumberFieldTamePlaces n` with
  `p ∉ S`, `S'` the set `S ∪ {p}`, `ψ` trivial on `kpAdeleSingle p (𝒪_p)` and `μ_p` with
  `IsKPPlaceHaar p μ_p`. Let `f(coverMap y) = ∏ᶠ_w Φ_w(y_w)` with `Φ_w = 1` on the lifted level for
  `w ∉ S`, and `f'(coverMap y) = ∏ᶠ_w Φ'_w(y_w)` with `Φ'_w = Φ_w` for `w ≠ p`. Let `x_b` be a
  family with `coverMap x_b = σ(w₀)⁻¹` whose component at `p` is `s_p(w₀)⁻¹` and lies in the
  lifted level, and `x` a family in the lifted level outside `S` with
  `Φ'_p(x_p g) = Φ'_p(g)` for all `g`. Then for every `u` in the local extension at `p`
  `Λ_{S'}(coverMap x · ι_p(u), f') = Λ_S(coverMap x, f) · J_p(Φ'_p)(u)`.
  When `Φ' = Φ` this is the identity of `kpPlaceSetWhittakerIntegral_insert_eq_mul`.
- `kpThetaWhittakerPlaceRelationsProperties_numberField_of_sections`: on the number field cover
  `D₀ = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` with its rational lift,
  for every injective `ε` and every Haar measure `μ` with `IsCovolumeOneAdeleHaar μ`,
  `KPPlaceSetWhittakerSeparationProperties … ε μ → KPThetaPlaceKernelSectionsProperties … ε →
  KPThetaWhittakerPlaceRelationsProperties … ε μ`.
- `kpThetaWhittakerPlaceRelationsStatement_of_sections`:
  `KPPlaceSetWhittakerSeparationStatement.{u} → KPThetaPlaceKernelSectionsStatement.{u} →
  KPThetaWhittakerPlaceRelationsStatement.{u}`, by the previous result.

## Proof of `kpPlaceSetWhittakerIntegral_insert_eq_mul_of_update`

The proof is that of `kpPlaceSetWhittakerIntegral_insert_eq_mul`, described in
`KPThetaWhittakerPlaceSplittingProof.md` ("The general splitting"), with `f'` in place of `f` on
the left side. Both sides are integrals over all coordinates `Y` of the indicator of the set `G_T`
of coordinates with `coverMap(x_Y) ∈ kpPlaceSetCover D T` times the integrand. On the left side the
product formula for `f'`, the separation of the factor at `p` of the finite product and of the
character, `Φ'_p(x_p g) = Φ'_p(g)` and `x_{b,p} = s_p(w₀)⁻¹` write the integrand times the indicator
of `G_{S'}` as `g(Y) h(Y_p)`: `g` is built from the factors `Φ'_w = Φ_w` at `w ≠ p`, so it is the
function `g` of the proof of `kpPlaceSetWhittakerIntegral_insert_eq_mul`, and `h` is the integrand
of the local Jacquet integral `J_p(Φ'_p)(u)`. The right side involves only `f`, and is treated as
there. The rest of the proof (the splitting of the Haar measure at `p` and the integration of the
factor `h`) is unchanged.

## Proof of `kpThetaWhittakerPlaceRelationsProperties_numberField_of_sections`

Apply the separation to `ω, H, ω', ψ` and the kernel sections to the data without `ψ`; they give
finite sets `S₁` and `S₂`. Fix a family `x_b` with `coverMap x_b = σ(w₀)⁻¹`
(`coverMap_surjective`). Take for `S₀` the union of `S₁`, `S₂`, the finite set
`kpStarExceptionalPlaces D H` (the places outside `kpNumberFieldTamePlaces n` and those where
`D.liftedLevel w ⊓ kpLocalTorusPreimage D w ≤ H w` fails), the finite set of places where `ψ` is
nontrivial on `kpAdeleSingle w (𝒪_w)`, and the finite set of places where `x_b` is outside the
lifted level.

Let `S ⊇ S₀`, `v ∉ S`, `c'` a coefficient function at `S ∪ {v}`, `μ_v` with `IsKPPlaceHaar v μ_v`
and `η ∈ H̃_𝔸(S)`. Since `v` is tame it is a finite place `p`. Let `φ` be in
`kpLocalInducedFunctions D hA p (H p) χ_p` with vanishing long intertwining integral; the goal is
`R(η) = 0` for `R(y) = ∑ᶠ_x c'(y ι_p(u_x)) J_p(φ)(u_x)`, the sum over the right cosets of `H p` in
the local torus preimage with representatives `u_x`.

1. **The separating tensor.** The separation at `S` gives a section `f₀` and a pure tensor
   `f ∈ 𝓕_*(ω')` with factors `Φ`, `Φ_w = 1` on the lifted level for `w ∉ S`, right invariant
   under `D.liftedLevelAway S`, with `Λ_S(η, f) ≠ 0` and `Λ_S(η', f) = 0` for every
   `η' ∈ H̃_𝔸(S)` outside the coset `(kpAdelicLocalProduct D H ⊓ kpPlaceSetCover D S) η` (the value
   at `ν = 0` of the flat family, `flatBorelFamily_zero`). In particular `f ≠ 0`, and some value
   `f(coverMap x₀)` is nonzero.
2. **The kernel section.** The kernel sections at `S`, `p`, `f`, `Φ`, `μ_v` and `φ` give
   `f₀' ∈ 𝓕₀(ω)` and `f' ∈ 𝓕_*(ω')` with factors `Function.update Φ p φ`, right invariant under
   `D.liftedLevelAway (S ∪ {p})`, with `θ(f₀') = 0`. The expansion of the coefficient function
   `c'` at `S ∪ {p}` (the third component of `IsKPThetaWhittakerCoefficientAt`) applied to `f₀'` and
   `f'` has left side the Whittaker coefficient of `θ(f₀') = 0` at `1`, which is `0` by
   `borelWhittakerCoefficient_zero_fun`. Hence
   `0 = ∑ᶠ_{y} c'(y) Λ_{S ∪ {p}}(y, f')`, the sum over `KPPlaceSetTorusCosets D H (S ∪ {p})`.
3. **The splitting.** For `η' = coverMap x_η ∈ H̃_𝔸(S)` (`mem_kpPlaceSetCover_iff`), the
   component `x_{η,p}` lies in the lifted level and the torus preimage, hence in `H p` since
   `p ∉ S₀`. The local law of the factor `Φ_p` (`RestrictedProductCocycleData.local_left_law`,
   using `f(coverMap x₀) ≠ 0`) at `1`, where `Φ_p = 1` on the lifted level, gives
   `χ_p(x_{η,p}) = 1` (`coe_kpLocalSphericalCharacter`); so `φ(x_{η,p} g) = φ(g)` by the law of
   `kpLocalInducedFunctions`. The component of `x_b` at `p` is `s_p(w₀)⁻¹`
   (`eq_inv_sectionMap_permGL_of_mem_liftedLevel`). The general splitting with `Φ' =
   Function.update Φ p φ` gives `Λ_{S ∪ {p}}(η' ι_p(u), f') = Λ_S(η', f) J_p(φ)(u)`.
4. **The sum over the cosets.** The function `y ↦ c'(y) Λ_{S ∪ {p}}(y, f')` is invariant under
   left multiplication by `kpAdelicLocalProduct D H ⊓ kpPlaceSetCover D (S ∪ {p})`: by the
   transformation law of `c'` (second component of `IsKPThetaWhittakerCoefficientAt`) and
   `kpPlaceSetWhittakerIntegral_mul_left`, the factors `(ω'(h) δ^{1/2}(h))^{∓1}` cancel. By
   `finsum_kpPlaceSetTorusCosets_insert` the sum of step 2 is
   `∑ᶠ_q ∑ᶠ_x c'(η_q ι_p(u_x)) Λ_{S ∪ {p}}(η_q ι_p(u_x), f')`, with `η_q` the representatives of the
   cosets `q ∈ KPPlaceSetTorusCosets D H S`; by step 3 the inner sum is `Λ_S(η_q, f) R(η_q)`
   (the local coset set is finite, `finite_kpLocalTorusCosets`).
5. **Separation.** For `q` other than the coset `q_η` of `η`, `Λ_S(η_q, f) = 0` by step 1, so
   `0 = Λ_S(η_{q_η}, f) R(η_{q_η})`. Write `η_{q_η} = h₀ η` with
   `h₀ ∈ kpAdelicLocalProduct D H ⊓ kpPlaceSetCover D S`. Then
   `Λ_S(h₀ η, f) = ω'(h₀) δ^{1/2}(h₀) Λ_S(η, f)` (`kpPlaceSetWhittakerIntegral_mul_left`) and
   `R(h₀ η) = (ω'(h₀) δ^{1/2}(h₀))⁻¹ R(η)` (the transformation law of `c'`, as
   `h₀ ∈ kpPlaceSetCover D (S ∪ {p})` and `η ι_p(u_x) ∈ H̃_𝔸(S ∪ {p})` by
   `localEmbedding_mem_kpPlaceSetTorus`). Hence `0 = Λ_S(η, f) R(η)`, and `R(η) = 0` since
   `Λ_S(η, f) ≠ 0`.
