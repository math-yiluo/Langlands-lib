# The finite part of the exceptional representation as a restricted tensor product

The module `Langlands.Covering.KazhdanPatterson.KPThetaFiniteFactorizationStatement` states the
consequence for the finite places, taken together, of Theorem II.2.1 of Kazhdan and Patterson
(§II.2, p. 118):

`(π_θ, V_θ) ≅ ⊗_{ℂ[μ_n(k)], v} (π_{0,v}, V₀(ω_v))`,  `V₀(ω_v) ≅ Im(I_{w₀} : V(ω'_v) → V(^{w₀}ω'_v))`.

Here `ω` is an exceptional quasicharacter, `V_θ` is the span of the residues `θ(·, f₀)` of the
Eisenstein series, `f₀ ∈ 𝓕₀(ω)`, on which the adelic cover acts by right translation, and `ω'_v`
extends the local component `ω_v` of `ω` to a maximal abelian subgroup of the covered torus. Let
the restricted product `G̃_f` of the factors at the finite places of the adelic cover act on `V_θ`
by right translation. The module states that some nonzero `G̃_f`-equivariant linear map from the
restricted tensor product `⊗'_{v < ∞} V₀(ω_v)` to `V_θ` exists, and that the images of these maps
span `V_θ`. The statement is the proposition
`Langlands.KazhdanPatterson.KPThetaFiniteFactorizationStatement`. It is not proved here.

The module `Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentStatement` states the same
consequence at one finite place at a time; its page describes the global and the local settings,
which are the same here.

## Setting

`K` is a number field and `n` a positive integer, with a primitive `n`-th root of unity in `K`
(`hζ`). `r` is a natural number and `c` an integer. The cover is
`D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs`, an extension of
`GL_r(𝔸_K)` by `μ_n(K)`, built from the restricted product `D.RestrictedLocalCovers` of the local
extensions `D.localCocycle w` (with respect to the lifted levels `D.liftedLevel w`) by
`D.coverMap`, which multiplies the coefficient coordinates. The places are
`KTheory.NumberFieldPlace K = HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K`, so a finite place `v`
is the index `.inl v`. The rest of the global setting (`hcoeff`, `hTor`, the rational lift, the
topologies with `hOpen` and `hπ`, the injective `ε : μ_n(K) →* ℂˣ`) is that of
`KPThetaFiniteComponentStatement`.

At a finite place `v`, `σ_v = WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ` is the
cocycle of the local theory on `GL_r(K_v)` with coefficients `μ_n(K_v)`,
`e_v = WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs` is the isomorphism from the
extension of the factor `D.localCocycle (.inl v)` to the extension of `σ_v`, and
`ε_v = kpFinitePlaceCoefficientCharacter hζ v ε hε` is the faithful character `ε ∘ ι_v⁻¹` of
`μ_n(K_v)`. The restricted tensor product is that of
`Langlands.Representation.RestrictedTensor`: for representations `ρ_i` of groups `G_i` on spaces
`V_i`, subgroups `H_i`, a finite set `E` and nonzero vectors `e_i ∈ V_i` for `i ∉ E`
(`RestrictedTensor.ReferenceVectors`) fixed by `H_i`, `RestrictedTensor.productRepresentation`
is the representation of the restricted product `RestrictedTensor.RestrictedGroup G H` (Mathlib's
cofinite `RestrictedProduct`) on the direct limit `RestrictedTensor.Product` of the finite tensor
products `⊗_{i ∈ S} V_i`, `S ⊇ E`, along `x ↦ x ⊗ e_i`.

## The definitions

- `RestrictedProductCocycleData.inlExtendByOne D`, for restricted-product cocycle data `D` indexed
  by a sum `ι₁ ⊕ ι₂`, is the homomorphism from the restricted product of the extensions
  `D.localCocycle (.inl j)` (with respect to `D.liftedLevel (.inl j)`) to `D.RestrictedLocalCovers`
  that extends a family by `1` at the indices `.inr j`. The family stays restricted because `1`
  lies in every lifted level. The lemmas `inlExtendByOne_apply_inl` and `inlExtendByOne_apply_inr`
  give its coordinates.
- `KPFinitePlaceImageSpace hζ c hc ρ v I`, for an intertwining map `I` of principal series of the
  local cover of `σ_v`, is the underlying complex vector space of
  `kpPrincipalSeriesIntertwinerImage _ I`, the image of `I`. Its additive group and its
  `ℂ`-module structure are those of the image, declared as instances on the new name.
- `kpFinitePlaceImageRepresentation hζ c hc ρ hJ s hs v I` is that image as a representation of
  the extension of the factor `D.localCocycle (.inl v)`: the representation of the local cover of
  `σ_v` on the image, composed with `e_v`.
- `IsKPFinitePlaceExceptionalRealization hζ c hc ρ hJ s hs ε hε ω v D_v P g hg I` collects the
  data of `KPThetaFiniteComponentProperties` at `v`: `e_v` is a homeomorphism for
  `D_v.topology`; `P.centralCharacter z = ω (j_v z)` for every `z` in the centre of the covered
  torus of `σ_v` with `j_v z ∈ kpPowerCenterPreimage D c`, where
  `j_v = WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs`; and there is a Haar
  measure `μ` on `kpIntertwiningSubgroup σ_v D_v _ g` with `HasKPIntertwiningIntegral _ P hg μ I`.
  Here `g` lies over the permutation matrix of `w₀ = Fin.revPerm` (`hg`) and `I` is an
  intertwining map from the principal series of `P` to that of `P.weylTwist hg`.

## The statement

`KPThetaFiniteFactorizationProperties hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε` has the hypotheses of
`KPThetaFiniteComponentProperties` up to the residue `θ`: `ω`, its exponent `l`, its root
characters `χ i j` and their completed L-functions `Λ i j`, the continued Eisenstein series `Eis`
meromorphic on `U`, and `θ` with `IsKPExceptionalResidue D 𝓕₀(ω) Λ Eis U θ`. Let
`V_θ = Submodule.span ℂ (θ '' 𝓕₀(ω))`. The proposition then requires the following for all
families, indexed by the finite places `v`, of local splitting data `D_v`, inducing data
`P_v : KPPrincipalSeriesCharacter σ_v D_v ε_v`, lifts `g_v` of `w₀` and intertwining maps `I_v`
from the principal series of `P_v` to that of its Weyl twist, such that
`IsKPFinitePlaceExceptionalRealization … ω v D_v P_v g_v _ I_v` holds at every `v`. For every
finite set `E` of finite places and every family `e` of nonzero vectors `e_v ∈ V₀(ω_v)`, `v ∉ E`,
each fixed by `D.liftedLevel (.inl v)` under `kpFinitePlaceImageRepresentation`,

`IsRightTranslationIsotypic (productRepresentation H ρ' E e _) (D.coverMap.comp D.inlExtendByOne) V_θ`,

where `H v = D.liftedLevel (.inl v)` and `ρ' v` is `kpFinitePlaceImageRepresentation … v I_v`.
So `G̃_f` acts on `V_θ` through `D.coverMap ∘ D.inlExtendByOne`. `IsRightTranslationIsotypic`
(from `KPThetaFiniteComponentStatement`) asks for a nonzero equivariant linear map into `V_θ` and
that the ranges of these maps span `V_θ`.

`KPThetaFiniteFactorizationStatement` asserts `KPThetaFiniteFactorizationProperties` for every
`K`, `n`, `hζ`, `r`, `c`, `hc`, `ρ`, `J`, `hJ`, `s`, `hs`, `hcoeff`, `hTor`, every choice of
topologies with `hOpen` and `hπ`, and every injective `ε`, with the rational lift
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift` and its projection identity.

## Reading of the statement

- At each finite place the realization hypothesis is the hypothesis of
  `KPThetaFiniteComponentProperties` on `D_v`, `P`, `g`, `μ` and `I`, with the Haar measure
  existentially quantified. Since `I` and `μ` enter only through `HasKPIntertwiningIntegral`, this
  is the same as quantifying over every Haar measure `μ`. The page of
  `KPThetaFiniteComponentStatement` explains the guard on the central character, the role of the
  homeomorphism and why the Haar measure does not change the image.
- Kazhdan and Patterson take the restricted tensor product with respect to vectors `ξ_v` invariant
  under `K*_v` at almost all places (p. 118). The statement quantifies over every finite `E` and
  every family of nonzero vectors fixed by the lifted levels outside `E`; it does not assert that
  such a family exists. Restricted tensor products whose reference vectors agree up to nonzero
  scalars outside a finite set are isomorphic. So when the vectors of `V₀(ω_v)` fixed by the lifted
  level form a line at all but finitely many places, as for the preferred vectors `ξ⁰_v` of the
  source (p. 118), the isomorphism class does not depend on the choice of `E` and `e`.
- The group `G̃_f` here is the restricted product of the local extensions at the finite places, not
  its image in the adelic cover. `D.coverMap` multiplies the coefficient coordinates, so its
  kernel on `G̃_f` consists of families of coefficients with product `1`. Each `V₀(ω_v)` is genuine
  for `ε_v`, and `e_v` is `ι_v` on the coefficients, so such a family acts on the restricted tensor
  product by `∏_v ε(ζ_v) = ε(∏_v ζ_v) = 1`. The tensor product over `ℂ[μ_n(k)]` of the source is
  the tensor product over `ℂ` here, since the coefficients act by scalars through the same `ε`.
- By Theorem II.2.1, `V_θ ≅ V_∞ ⊗_ℂ ⊗'_{v < ∞} V₀(ω_v)` as representations of `G̃_f`, with an
  archimedean part `V_∞`. The smoothness of p. 108 is joint in the archimedean places, so `V_∞` is
  to be read as a space of smooth vectors for the product of the archimedean groups (the image of
  the archimedean long operator on joint smooth sections, step 3 below), not as the algebraic
  tensor product of the archimedean factors. For a fixed vector `y ∈ V_∞`, `x ↦ y ⊗ x` is a
  `G̃_f`-equivariant map from the restricted tensor product, and these maps span `V_θ`. This is the
  content of the Lean statement. The archimedean part `V_∞` serves as the multiplicity space for
  this restriction to the finite-place group; this module does not describe it.

## Comparison with the sources

- Kazhdan and Patterson state Theorem II.2.1 at every place, as an isomorphism with a restricted
  tensor product. The Lean statement treats the finite places together and states the consequence
  above.
- Their `V(ω'_v)` is the principal series induced from an extension `ω'_v` of `ω_v` to a maximal
  abelian subgroup. Up to isomorphism it depends only on `ω_v` (§I.1, p. 58), and so does the class
  of `V₀(ω'_v)` (§I.2, p. 73). The Lean statement quantifies over every such extension at every
  place, every lift of `w₀` and every Haar measure.
- Their proof is the remark that the theorem is an immediate consequence of Theorem II.1.4
  (p. 114). The page of `KPExceptionalResidueStatement` explains why the right-hand side of
  Theorem II.1.4 diverges as printed; the expected proof below uses the constant term of `θ`.
- The local components are taken with the Hilbert symbol of Kazhdan and Patterson, as in
  `KPThetaFiniteComponentStatement`, whose page compares the conventions.

## The expected proof

1. By `KPExceptionalGlobalKernelStatement`, the constant term of `θ f` along the Borel subgroup is
   `Ĩ_{w₀} f`, the normalized limit at `ω` of the long intertwining integral. The maps `f ↦ θ f`
   and `f ↦ Ĩ_{w₀} f` commute with right translation and have the same kernel on `𝓕₀(ω)`.
2. Functions in `𝓕₀(ω)` do not factor over the places. Kazhdan and Patterson pass (p. 109, from
   §0.3) to the second realization `𝓕_*(ω_*)`, induced from an extension `ω_*` of `ω` to the
   adelic maximal abelian subgroup `H̃_{*,𝔸}`, by mutually inverse isomorphisms
   `f₀ ↦ f_*`, `f_*(g) = ∫ (ω_* μ_𝔸)(h)⁻¹ f₀(hg) dh`, and `f_* ↦ f₀`,
   `f₀(g) = Σ_h f_*(hg)`. Both commute with right translation. The smoothness of p. 108 is joint
   in the archimedean places and fixes a finite level, so every `f_*` is a finite sum of terms
   `f_{*,∞} ⊗ ⊗'_{v<∞} f_{*,v}`. Here `f_{*,∞}` is a smooth section for the product `G̃_∞` of the
   archimedean groups, in general not a finite sum of products of sections at the separate
   archimedean places; `f_{*,v} ∈ V(ω_{*,v})` at the finite places; and at almost all finite `v`
   the factor `f_{*,v}` is the `K*_v`-invariant vector `f⁰_{*,v}` with `f⁰_{*,v}(1) = 1`. Indeed,
   at a fixed finite level the fixed vectors of the finite-place part form the tensor product of
   the local fixed spaces (p. 109), which are finite-dimensional, and lines at almost all places;
   expanding `f_*` in a basis of pure tensors of this space gives coefficients that are smooth
   sections for `G̃_∞`.
3. On a term `f_{*,∞} ⊗ ⊗'_{v<∞} f_{*,v}`, `Ĩ_{w₀} f₀` is a nonzero constant `c` times
   `I''_{w₀,∞}(f_{*,∞}) ⊗ ⊗_{v<∞} I''_{w₀,v}(f_{*,v})`. Here `I''_{w,v}` at a finite place is the
   normalized local operator of p. 112, the product over `α > 0` with `wα < 0` of
   `|n|_v^{-1/2} ε_v(ω^n_α, e_{0,v}) L_v(|·| ω^n_α) L_v(ω^n_α)⁻¹` times `I_{w,v}`, and
   `I''_{w₀,∞}` is the normalized long operator of `G̃_∞`: the integral over the product of the
   archimedean unipotent groups times the product of the archimedean normalizing factors of
   p. 112. On products of sections at the separate archimedean places it is
   `⊗_{v|∞} I''_{w₀,v}`, and on pure tensors over all places the displayed identity is the
   factorization of p. 114. For a joint archimedean factor the same argument applies: in the range
   of convergence the integral over `N(𝔸)` splits by Fubini into the integral over the product of
   the archimedean unipotent groups and the integrals at the finite places, and the identity
   persists at `ω` by continuation. Page 114
   prints the constant as `Z_k(2)^{-(r-1)} Z_k(3)^{-(r-2)} ⋯ Z_k(r)⁻¹`; the global functional
   equations used on p. 112 contribute the further factor `∏_{i<j} ε(χ_{(i,j)})⁻¹`, which is
   nonzero. The normalized operators matter at almost all places. By Proposition I.2.4 (p. 63),
   `I_{w₀,v} f⁰_{*,v}` is the product of the ratios `L_v(ω^n_α)/L_v(|·| ω^n_α)` times the spherical
   vector of the target. At the exceptional point the product of these scalars over the places
   diverges: for `K = ℚ`, `n = 1` and `r = 2`, with the Haar measure giving `ℤ_p` mass one, the
   scalar at `p` is `L_p(1)/L_p(2) = 1 + p⁻¹`. So the raw local integrals do not factor
   `Ĩ_{w₀}`, while `I''_{w₀,v} f⁰_{*,v}` is the spherical vector of the target with value `1` at
   the identity at almost all `v`.
4. At a finite place the multiplier relating `I''_{w₀,v}` and `I_{w₀,v}` is finite and nonzero at
   `ω_v`, so `I''_{w₀,v}` has the same image `V₀(ω_v)` as the standard integral of the Lean
   premise. A different Haar measure, a different lift of `w₀` or a different extension `ω'_v`
   changes the image only up to an equivariant isomorphism (§I.1, p. 58; §I.2, p. 73).
5. At almost all `v` the vectors of the target principal series fixed by the lifted level form a
   line (Lemma I.1.3, p. 60), which contains the nonzero vector `I''_{w₀,v} f⁰_{*,v}`. So
   `e_v = c_v · I''_{w₀,v} f⁰_{*,v}` with `c_v ≠ 0`. Multiplying the factor at each
   such `v` by `c_v⁻¹` is an equivariant isomorphism of that factor. These local rescalings
   identify the restricted tensor product built from the `e_v` with the one built from the vectors
   `I''_{w₀,v} f⁰_{*,v}`.
6. Fix one smooth section `f_{*,∞}` for `G̃_∞`. The assignment
   `⊗_{v<∞} I''_{w₀,v}(f_{*,v}) ↦ θ(f₀)`, where `f₀ ∈ 𝓕₀(ω)` corresponds under step 2 to
   `f_{*,∞} ⊗ ⊗'_{v<∞} f_{*,v}`, is well defined on the restricted tensor product: by step 3, for a
   linear combination of such tensors whose images `⊗_{v<∞} I''_{w₀,v}(f_{*,v})` cancel, the
   corresponding `Ĩ_{w₀} f₀` is `c · I''_{w₀,∞}(f_{*,∞})` tensored with `0`, so it vanishes, and
   `θ(f₀) = 0` by step 1. It is `G̃_f`-equivariant because the transfer and `θ` commute with right
   translation. By step 2, as `f_{*,∞}` ranges over the smooth sections for `G̃_∞`, the images of
   these maps span `V_θ`.
7. Some such map is nonzero, because `Ĩ_{w₀}` is nonzero.

In the Library this needs, besides `KPExceptionalGlobalKernelStatement`, the second realization
`𝓕_*(ω_*)` with its transfer to `𝓕₀(ω)` and its decomposition into a joint archimedean factor and
local principal series at the finite places, the factorization of `Ĩ_{w₀}` into the normalized
archimedean long operator `I''_{w₀,∞}` and the normalized local operators `I''_{w₀,v}`, the unramified
computation of `I_{w₀,v}` on the spherical vector (Proposition I.2.4), the line of fixed vectors
(Lemma I.1.3), and the independence of the principal series and of `V₀` from the inducing
datum.

## Sources and provenance

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  DOI 10.1007/BF02698770. Source `kazhdan-patterson-1984-metaplectic-forms`. PDF page = printed
  page − 33. §II.2, printed p. 118 (PDF p. 85): restricted tensor products over `ℂ[μ_n(k)]` with
  respect to `K*_v`-invariant vectors `ξ⁰_v` at almost all places, `V_θ`, `π_θ`, `ω = ⊗_v ω_v`,
  Theorem II.2.1 and its proof from Theorem II.1.4, and the preferred vectors of `V_{0,v}` at
  almost all places. Printed p. 109 (PDF p. 76): the second realization `𝓕_*(ω_*)` and its
  transfer to `𝓕₀`. Printed p. 112 (PDF p. 79): the normalized local operators `I''_{w,v}`.
  Printed p. 114 (PDF p. 81): the constant term of `θ` and the factorization of `Ĩ_{w₀}` through
  `⊗_v I''_{w₀,v}`. §I.1, printed p. 58 (PDF p. 25) and §I.2, printed p. 73 (PDF p. 40): the
  classes of `V(ω')` and `V₀(ω')` depend only on `ω`. Lemma I.1.3, printed p. 60 (PDF p. 27), and
  Proposition I.2.4, printed p. 63 (PDF p. 30): the line of spherical vectors and the value of
  `I_{w,v}` on the spherical vector.
