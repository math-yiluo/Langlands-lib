# The Borel constant term of the Kazhdan–Patterson Eisenstein series

Module `Langlands.Covering.KazhdanPatterson.KPEisensteinBorelExpansion`. The topological lemma is in
the namespace `Langlands.Covering.GenuineAutomorphic`, the results on the Kazhdan–Patterson cover
in `Langlands.KazhdanPatterson`.

In the range of absolute convergence, the module proves the constant-term formula of
Kazhdan and Patterson for their Eisenstein series on the cover of `GL_r(𝔸_K)`:

`E_N(g, f) = ∑_{w ∈ S_r} I_w f (g)`, with `I_w f (g) = ∫_{N_w(𝔸)} f(w⁻¹ n g) dn`.

It also proves that every intertwining integrand `n ↦ f(w⁻¹ n g)` is integrable. Here `f ∈ 𝓕₀(ω)`,
`E(g, f) = ∑_{γ ∈ B(K) \ GL_r(K)} f(σ(γ) g)` is `kpEisensteinSeries D σ f`, and `E_N` is the constant
term along the unipotent radical `N` of the Borel subgroup.

## Setting

The variables of the section `General` of `KPEisensteinSeries.lean`: cocycle data `D` for the tame
level with coefficient group `A`, the parameter `c`, the topologies of the local covers, `hOpen`,
`hπ`, `hA`, and the rational lift `σ` with `hσ`. The topology on the cover is `D.adelicTopology`,
and `μ` is a measure on `𝔸_K` with the Borel σ-algebra. The theorem further assumes:

- `A` is finite;
- `μ` is a Haar measure of covolume one (`IsCovolumeOneAdeleHaar μ`);
- `ω` is a quasicharacter of `H̃_{n,𝔸} Z̃_𝔸` in the sense of `IsKPEisensteinCharacter D c σ ε ω`;
- `l` is its real exponent (`IsKPEisensteinExponent D c ω l`);
- `l` is dominant: `lᵢ - lᵢ₊₁ > 1` for consecutive coordinates (`IsKPEisensteinDominant l`).

## Definition

- `kpBorelConstantTerm D hOpen hπ hA σ hσ φ`: the constant term of `φ` along the Borel subgroup on
  the Kazhdan–Patterson cover. It is `borelConstantTerm` of `GenuineBorelConstantTerm.lean` for the
  lift family `kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ`. That is, the iterated average
  of `φ` over the lifted block unipotent radicals `N_j(K) \ N_j(𝔸)`, each average taken for the
  Haar probability measure on the corresponding matrix group over `𝔸_K / K`.

## Results

- `weaklyLocallyCompactSpace_of_isLocalHomeomorph` (namespace
  `Langlands.Covering.GenuineAutomorphic`): a topological space with a local homeomorphism to a
  locally compact space is weakly locally compact.
- `kpBorelConstantTerm_kpEisensteinSeries`: under the assumptions of the setting, for
  `f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω` and every `g` in the cover, the following hold.
  For every permutation `w` the function `borelIntertwiningIntegrand U w f g` is integrable for the
  product measure `Measure.pi fun _ => μ`, where `U` is the lift family above. Moreover

  `kpBorelConstantTerm D hOpen hπ hA σ hσ (kpEisensteinSeries D σ f) g =
    ∑ w, borelIntertwiningIntegral U μ w f g`.

## Proofs

**Weak local compactness.** Let `x` be a point and `e` a partial homeomorphism of the local
homeomorphism with `x` in its source. The target of `e` is an open neighbourhood of `e x`. By local
compactness it contains a compact neighbourhood `C` of `e x`. The image of `C` under the inverse of
`e` is compact, because the inverse is continuous on the target. It is a neighbourhood of
`e⁻¹(e x) = x`, because the inverse is a partial homeomorphism whose source is the target of `e`.

**Borel expansion.** The theorem is `borelConstantTerm_genuineEisensteinSeries` of
`GenuineBorelEisensteinUnfolding.lean`, applied with the following inputs.

- The cover is a topological group (`RestrictedProductCocycleData.adelic_isTopologicalGroup`).
- The cover is weakly locally compact, by the lemma above. Its projection to `GL_r(𝔸_K)` is a local
  homeomorphism (`kpNumberFieldAdelicProjection_isLocalHomeomorph`), and `GL_r(𝔸_K)` is locally
  compact.
- `𝔸_K / K` is compact (`compactSpace_adeleQuotient`).
- The kernel of the projection is central (`kpNumberFieldAdelicProjection_ker_commute`) and killed
  by `n` (`kpNumberFieldAdelicProjection_ker_pow`), and the projection is surjective.
- The lift `l` of the adelic upper unitriangular group is the canonical splitting
  `borelUnipotentSplitting`. It lies over the inclusion. It is continuous
  (`continuous_borelUnipotentSplitting`), agrees with `σ` on rational points
  (`borelUnipotentSplitting_rational`), and is compatible with the block lifts
  (`isCompatibleBorelLift_splitting`).
- `f` is continuous and left invariant under the lifted block unipotent radicals, both by the
  definition of `kpEisensteinSections`. It is left invariant under `σ(B(K))`
  (`kpEisensteinSectionsBorelInvariance`).
- Summable majorants of the terms `f(σ(γ) g)`, uniform on compact sets
  (`HasSummableBorelMajorants`), are exactly the conclusion of `kpEisensteinAbsoluteConvergence`
  under the assumptions on `A`, `ω` and `l`.

## Relation to the source

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.1, Proposition II.1.2
(printed p. 110), state that `∫_{N_k \ N_𝔸} E(ng, ω, f₀) dn = ∑_{w ∈ W} (I_w f₀)(g)`, with
`I_w f₀ (g) = ∫ f₀(w⁻¹ n g) dn` over `N_w(𝔸)`. They prove it from the Bruhat decomposition, in the
range where the Eisenstein series converges absolutely (printed p. 109). This module proves that
formula for the Library's Eisenstein series of a section `f ∈ 𝓕₀(ω)` with dominant exponent. The
constant term is the iterated average over the block unipotent radicals (`borelConstantTerm`), and
the measure on `N_w(𝔸)` is the product of the additive Haar measure `μ` of covolume one over the
coordinates of `N_w`. The further assertions of Proposition II.1.2, that `I_w` maps `𝓕₀(ω)` to
`𝓕₀(ʷω)` and that `I_w` factors into local operators, are not part of this module.

[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
