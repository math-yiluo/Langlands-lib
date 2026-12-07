# The induced law of the Kazhdan–Patterson intertwining integrals

Module `Langlands.Covering.KazhdanPatterson.KPIntertwiningInducedLaw`. The general results are in
the namespace `Langlands.Covering.GenuineAutomorphic`, the results on the Kazhdan–Patterson cover
in `Langlands.KazhdanPatterson`.

For a section `f ∈ 𝓕₀(ω)` of Kazhdan and Patterson (`kpEisensteinSections`), the flat family `F`
through `f` (`IsFlatBorelFamily`) and a permutation `w`, the module considers the
height-normalized intertwining integral

`Mν(g) = I_w (F ν) g / ∏ᵢ ‖tᵢ‖^{(wν)ᵢ}`, with `(wν)ᵢ = ν_{w⁻¹ i}`,

where `t` is the diagonal of an Iwasawa factorization of the image of `g` and `‖·‖` is the idele
norm. In Lean, `Mν` is `kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F ν) ν`, and
`I_w (F ν) g = ∏ᵢ ‖tᵢ‖^{(wν)ᵢ} · Mν(g)`, the normalization used for `Mw` in
`KPEisensteinContinuationProperties`. The module proves that `Mν` satisfies the left
transformation law of `𝓕₀(ω₁)` for the conjugate character `ω₁ = ʷω` and is left invariant under
the rational diagonal torus, for every `ν ∈ ℂʳ`. So `Mν ∈ 𝓕₀(ω₁)` as soon as `Mν` is continuous,
smooth in the archimedean directions and of finite level. The statements are algebraic: where the
intertwining integrand is not integrable the Bochner integral is `0` and they still hold.

## Setting

General part: `p : E →* GL_r(𝔸_K)`, `s : GL_r(K) →* E`, `U : UnipotentLiftFamily p s`. For the
intertwining integral, as in `borelIntertwiningIntegral_diagonal_mul` of
`GenuineBorelIntertwiningTorus.lean`: the kernel of `p` is central and killed by a positive integer
`n`, `l` is a homomorphic lift of the adelic upper unitriangular group compatible with the block
lifts of `U` (`IsCompatibleBorelLift U l`), and `μ` is a σ-finite additive Haar measure on `𝔸_K`
with the Borel σ-algebra.

Kazhdan–Patterson part: the variables of the section `General` of `KPEisensteinSeries.lean`
(cocycle data `D` for the tame level, the parameter `c`, the topologies of the local covers,
`hOpen`, `hπ`, `hA`, the rational lift `σ` with `hσ`), the lift family
`kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ`, and an additive Haar measure `μ` on `𝔸_K`
of covolume one (`IsCovolumeOneAdeleHaar μ`). `ω₁` is the conjugate of `ω` by `σ(P_w)`
(`IsConjugateCharacter (σ (permGL K w)) ω ω₁`), as in `KPEisensteinContinuationProperties`.

## Results

General results (namespace `Langlands.Covering.GenuineAutomorphic`):

- `Langlands.KazhdanPatterson.rational_diagonalMatrixUnits`: the image in `GL_r(𝔸_K)` of the rational diagonal matrix
  `diag(d)` is the diagonal matrix of the principal ideles `diagonalUnits K (dₖ)`.
- `borelHeightCharacter_diagonalUnits`: `∏ₖ ‖dₖ‖^{νₖ} = 1` for principal ideles (product formula).
- `IsFlatBorelFamily.apply_mem_rationalTorusInvariantFunctions`: if `f` is left invariant under
  `s(T(K))` (`rationalTorusInvariantFunctions s`), so is every member `F ν` of a flat family
  through `f`.
- `flatBorelFamily_mem_rationalTorusInvariantFunctions`: the same for `flatBorelFamily p G ν`.
- `borelIntertwiningIntegral_mem_rationalTorusInvariantFunctions`: if `f` is left invariant under
  `s(T(K))`, so is `borelIntertwiningIntegral U μ w f`.

On the Kazhdan–Patterson cover (namespace `Langlands.KazhdanPatterson`), the definition:

- `kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w G ν`: the function
  `g ↦ I_w G g / ∏ᵢ ‖tᵢ‖^{(wν)ᵢ}`, defined as
  `flatBorelFamily p (borelIntertwiningIntegral U μ w G) (-fun i => ν (w⁻¹ i))` for
  `p = kpNumberFieldAdelicProjection D` and `U = kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ`,
  with the topology `D.adelicTopology` on the cover.

and the results:

- `kpPowerCenterImage_le_range`: `kpPowerCenterImage K r n c` consists of diagonal matrices.
- `kpPowerCenterPreimage_le_borelTorusPreimage`: `H̃_{n,𝔸} Z̃_𝔸 = kpPowerCenterPreimage D c` lies in
  `borelTorusPreimage (kpNumberFieldAdelicProjection D)`.
- `borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining`: `I_w G g` equals
  `borelHeightCharacter (fun i => ν (w⁻¹ i)) t * kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w G ν g`
  for every Iwasawa diagonal `t` of the image of `g`; this is the form of the first clause of
  `KPEisensteinContinuationProperties`.
- `isBorelInducedLaw_kpNormalizedIntertwining`: for `f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω`,
  the flat family `F` through `f`, `ω₁` the conjugate of `ω` by `σ(P_w)` and every `ν`, the function
  `Mν` satisfies `IsBorelInducedLaw` for `kpPowerCenterPreimage D c` and `ω₁`, and lies in
  `rationalTorusInvariantFunctions σ`.
- `kpNormalizedIntertwining_mem_kpEisensteinSections`: under the same hypotheses, if `Mν` is
  continuous for `D.adelicTopology`, satisfies `IsArchimedeanSmooth` and `HasFiniteLevel`, then
  `Mν ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω₁`.

## Proofs

**Rational diagonal matrices.** Entrywise computation of `AdelicGL.rational`. The height
character of principal ideles is `1` because `IdeleAbsoluteValue.full K (diagonalUnits K a) = 1`
(`IdeleAbsoluteValue.full_diagonalUnits`).

**Flat families.** Let `t` be an Iwasawa diagonal of `p(e)`. Since `p(s(diag d)) = diag(d)` with
principal ideles (`UnipotentLiftFamily.map_rational`), `p(s(diag d) e)` has the Iwasawa diagonal
`d t` (`IsBorelIwasawaDiagonal.diagonal_mul`), so `F ν (s(diag d) e) = ∏ ‖dₖ‖^{νₖ} ∏ ‖tₖ‖^{νₖ}
f(s(diag d) e) = F ν (e)`.

**Intertwining integrals.** `borelIntertwiningIntegral_diagonal_mul` with `m = s(diag d)` and
`c = 1` gives `I_w f (s(diag d) g) = ∏ |dᵢ| / |dⱼ| · I_w f (g)`, the product over the coordinates of
`N_w`. Its hypothesis holds because `s(P_w)⁻¹ s(diag d) s(P_w) = s(diag(d ∘ w))`
(`permGL_inv_mul_diagonalMatrixUnits_mul`) and `f` is invariant under `s(diag(d ∘ w))`. Every
factor is `1/1` by the product formula.

**Kazhdan–Patterson cover.** The factorization of `I_w G` is
`eq_borelHeightCharacter_mul_flatBorelFamily_neg` of `GenuineBorelFlatTorusLaw.lean`.
`kpPowerCenterImage` is the image of a subgroup of `(𝔸_K^×)^r` under
`diagonalMatrixUnits`, hence lies in its range. The kernel of `kpNumberFieldAdelicProjection D` is
central (`kpNumberFieldAdelicProjection_ker_commute`) and killed by `n`
(`kpNumberFieldAdelicProjection_ker_pow`), the projection is surjective, and the canonical
splitting `borelUnipotentSplitting` is a compatible lift (`isCompatibleBorelLift_splitting`). A
Haar measure of covolume one is a Haar measure, and it is σ-finite because `𝔸_K` is locally compact
and second countable. Then `isBorelInducedLaw_flatBorelFamily_borelIntertwiningIntegral` of
`GenuineBorelFlatTorusLaw.lean` gives the transformation law for `ω₁`, and the general results above
give rational torus invariance: `F ν` is invariant because `f` is, then `I_w (F ν)`, then `Mν`.
Membership in `kpEisensteinSections` is the conjunction of the regularity hypotheses, the law and
the invariance.

## Relation to the source

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.1, induce from
`H*_k H̃_{n,𝔸} Z̃_𝔸` and state in Proposition II.1.2 (printed p. 110) that `I_w` maps `𝓕₀(ω)` to
`𝓕₀(ʷω)`. For the flat sections `f_ν` through `f ∈ 𝓕₀(ω)`, this module proves the parts of that
claim that do not involve analysis: `I_w f_ν`, divided by the height character of `wν`, has the
transformation law of `𝓕₀(ʷω)` and is invariant under the rational torus. It does not prove
continuity, archimedean smoothness or finite level of these functions; the last result takes them
as hypotheses.

[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
