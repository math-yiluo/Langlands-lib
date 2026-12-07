# The Borel expansion of the Kazhdan–Patterson Eisenstein series of a flat family

Module `Langlands.Covering.KazhdanPatterson.KPEisensteinFlatBorelExpansion`. The two lemmas on Iwasawa
weights are in the namespace `Langlands.Covering.GenuineAutomorphic`, the results on the
Kazhdan–Patterson cover in `Langlands.KazhdanPatterson`.

The module extends the constant-term formula of `KPEisensteinBorelExpansion.lean` from a section
`f ∈ 𝓕₀(ω)` with dominant exponent to the members of the flat family through `f`. If `f` has real
exponent `l` and `F` is the flat family through `f`, then `F ν` is the section `f` twisted by the
complex Iwasawa height character of `ν`. Its Eisenstein series converges absolutely as soon as
`l + Re ν` is dominant, and in that range

`E_N(g, F ν) = ∑_{w ∈ S_r} I_w (F ν) (g)`, with `I_w φ (g) = ∫_{N_w(𝔸)} φ(w⁻¹ n g) dn`,

and every intertwining integrand `n ↦ F ν (w⁻¹ n g)` is integrable. This is the open set of
parameters on which the continuation of the Eisenstein series and of the intertwining integrals
starts.

## Setting

The variables of the section `General` of `KPEisensteinSeries.lean`: cocycle data `D` for the tame
level with coefficient group `A`, the parameter `c`, the topologies of the local covers, `hOpen`,
`hπ`, `hA`, and the rational lift `σ` with `hσ`. The topology on the cover is `D.adelicTopology`,
and `μ` is a measure on `𝔸_K` with the Borel σ-algebra.

## Definition

- `kpEisensteinConvergenceSet l` for `l : Fin r → ℝ`: the set of `ν : Fin r → ℂ` such that the real
  vector `i ↦ l i + Re (ν i)` satisfies `IsKPEisensteinDominant`, that is
  `(lᵢ + Re νᵢ) - (lᵢ₊₁ + Re νᵢ₊₁) > 1` for consecutive coordinates.

## Results

- `iwasawaWeight_add`: `iwasawaWeight K r (s + s') g = iwasawaWeight K r s g * iwasawaWeight K r s' g`.
- `norm_borelIwasawaHeightCharacter`: `‖borelIwasawaHeightCharacter ν g‖` is
  `iwasawaWeight K r (fun i => Re (ν i)) g`.
- `isOpen_kpEisensteinConvergenceSet`: `kpEisensteinConvergenceSet l` is open in `ℂʳ`.
- `HasKPEisensteinSphericalBound.flatBorelFamily`: if `f` satisfies the spherical bound
  `HasKPEisensteinSphericalBound D l f`, then `flatBorelFamily (kpNumberFieldAdelicProjection D) f ν`
  satisfies `HasKPEisensteinSphericalBound D (fun i => l i + Re (ν i))`, with the same constant.
- `kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily`: assume that `A` is finite, `μ` is a
  Haar measure of covolume one (`IsCovolumeOneAdeleHaar μ`), `ω` is a quasicharacter in the sense of
  `IsKPEisensteinCharacter D c σ ε ω` with real exponent `l` (`IsKPEisensteinExponent D c ω l`),
  `f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω`, `F` is a flat family through `f`
  (`IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F`), and
  `ν ∈ kpEisensteinConvergenceSet l`. Then for every `g` in the cover the following hold. For every
  permutation `w` the function `borelIntertwiningIntegrand U w (F ν) g` is integrable for the product
  measure `Measure.pi fun _ => μ`, where `U` is `kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ`.
  Moreover

  `kpBorelConstantTerm D hOpen hπ hA σ hσ (kpEisensteinSeries D σ (F ν)) g =
    ∑ w, borelIntertwiningIntegral U μ w (F ν) g`.

  No dominance of `l` itself is assumed.

## Proofs

**Iwasawa weights.** `iwasawaWeight K r s g` is the product over `i` of the `s i`-th powers of the
positive real Iwasawa norms `xᵢ = iwasawaNorm K r i g`, so additivity in `s` is `Real.rpow_add`. The
height character is `exp (∑ᵢ νᵢ · log xᵢ)`; the norm of a complex exponential is the exponential of
the real part, and `exp (Re νᵢ · log xᵢ) = xᵢ ^ Re νᵢ` because `xᵢ > 0`.

**Openness.** `kpEisensteinConvergenceSet l` is the finite intersection over pairs `(i, j)` of the
sets where `j = i + 1` implies `1 < (lᵢ + Re νᵢ) - (lⱼ + Re νⱼ)`. For consecutive pairs this is a
strict inequality between continuous functions of `ν`; for the other pairs the set is all of `ℂʳ`.

**Spherical bound.** By `flatBorelFamily_eq_borelIwasawaHeightCharacter`, `F ν x` is the height
character of `ν` at the image of `x` times `f x`. Its norm is the Iwasawa weight of `Re ν` times
`‖f x‖`, and `‖f x‖ ≤ M · iwasawaWeight (l + ρ)`. Since the Iwasawa weight of `l + Re ν + ρ` is the
product of those of `Re ν` and `l + ρ`, the bound follows with the same `M`.

**Borel expansion.** A flat family through `f` equals `flatBorelFamily (kpNumberFieldAdelicProjection D) f`
(`IsFlatBorelFamily.eq_flatBorelFamily`), so it suffices to treat that family. The theorem is
`borelConstantTerm_genuineEisensteinSeries` of `GenuineBorelEisensteinUnfolding.lean`, applied as in
`kpBorelConstantTerm_kpEisensteinSeries` (the cover is a weakly locally compact topological group,
`𝔸_K / K` is compact, the projection has central kernel killed by `n`, and the unipotent lift is the
continuous canonical splitting `borelUnipotentSplitting`), with these inputs for `F ν`.

- Continuity: `continuous_flatBorelFamily` gives joint continuity in `(ν, x)`; restrict to a fixed
  `ν`. The section `f` is continuous by the definition of `kpEisensteinSections`.
- Left invariance under `σ(B(K))`: `flatBorelFamily_rational_borel_mul`, from the invariance of `f`
  (`kpEisensteinSectionsBorelInvariance`).
- Left invariance under the lifted block unipotent radicals: the second component of
  `isBorelInducedLaw_of_isFlatBorelFamily`, applied to the induced law of `f` from the definition of
  `kpEisensteinSections`, with `kpPowerCenterPreimage_le_borelPreimage` and
  `kpPowerCenterPreimage_le_borelTorusPreimage`.
- Summable majorants uniform on compact sets: by `kpEisensteinSection_exists_norm_le_iwasawaWeight`,
  `f` satisfies the spherical bound with exponent `l`. By the bound for flat families above, `F ν`
  satisfies it with exponent `l + Re ν`, which is dominant. Then
  `exists_kpEisensteinSummableMajorant_of_sphericalBound` gives the majorants.

## Relation to the source

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.1, consider the
sections `f₀ ∈ 𝓕₀(ω)` and their twists by unramified characters of the torus (printed p. 108). The
Eisenstein series `E(g, ω, f₀)` converges absolutely when the exponent of `ω` lies in the dominant
range (printed p. 109), and Proposition II.1.2 (printed p. 110) states
`∫_{N_k \ N_𝔸} E(ng, ω, f₀) dn = ∑_{w ∈ W} (I_w f₀)(g)` in that range. The members of the flat
family are those twists, with exponent shifted by `Re ν`; this module records the formula of
Proposition II.1.2 on the resulting open set of parameters `ν`. The constant term is the iterated
average over the block unipotent radicals (`borelConstantTerm`), and the measure on `N_w(𝔸)` is the
product of the additive Haar measure `μ` of covolume one over the coordinates of `N_w`.

[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)

`hasSummableBorelMajorants_flatBorelFamily` supplies the compact-uniform majorants used in the Borel expansion in the convergence region.
