# Common convergence domains of the three integrals of a triple `(ψ₀, ψ₁, ψ₀⁻¹)`

Lean module: `Langlands.Representation.Plancherel.DynamicCommonLeviTripleDomain`,
namespaces `Langlands.Plancherel.DynamicCommonLeviPresentations` (presentations and root
signs) and `Langlands.Plancherel.ActualCommonLeviV3` (thresholds and the triple domain).

## Purpose and status

Waldspurger's proof of IV.3 (1) composes standard intertwining operators of parabolic
subgroups with a common Levi: for three such parabolics `P₀`, `P₁`, `P₂` the composition
formula IV.1 (12) relates `J_{P₂|P₁} ∘ J_{P₁|P₀}` and `J_{P₂|P₀}`. To use it as an identity of
convergent integrals one needs parameters at which all three integrals converge. This module
proves that, for an admissible inducing representation of finite length and a triple in which
the third parabolic is opposite to the first, the three full-domain regions share a nonempty
open set of unramified parameters.

All results are proved. The module contains no `sorry` and adds no axioms; its declarations
use only `propext`, `Classical.choice` and `Quot.sound` beyond their dependencies.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333, registered as
`waldspurger-2003-plancherel` (PDF page = printed page − 234).

- Théorème IV.1.1, printed p.278 / PDF p.44: for `π` of finite length there is `R ∈ ℝ`
  such that `J_{P'|P}(π ⊗ χ)` is defined by convergent integrals whenever
  `⟨Re(χ), α⟩ > R` for every `α ∈ Σ(P) ∩ Σ(P̄')`.
- IV.1 (12), printed p.283 / PDF p.49: if `d(P', P) = d(P', P'') + d(P'', P)`, then
  `J_{P'|P}(π) = J_{P'|P''}(π) J_{P''|P}(π)`.

The module proves the convergence statement used there for three operators at once: the
cones of the three pairs, each translated by its own threshold, have a common point, because
every root tested in one of the three conditions (positive on the source parabolic and
negative on the target parabolic) is positive on the cocharacter `ψ₀`.

## Data

`F` is a nonarchimedean local field (universe `u`) and `G` a connected reductive group over
`F` (`hG`). `χ` is a cocharacter of `G`; all parameters are unramified characters of the
centralizer scheme `parameterScheme χ` of `χ` (`unramifiedCharacters (normCharacters χ)`).
`K` is a compact open subgroup of `G(F)` (`hK`). `A` is a smooth complex representation of the
Levi `levi χ`. For cocharacters `ψ`, `ψ'` with `Z_G(ψ) = Z_G(ψ') = Z_G(χ)`,
`pairFullDomainRegion χ K hK ψ hψ ψ' A` (module `DynamicCommonLeviCompact`) is the set of
parameters at which the standard integral from `P_G(ψ)` to `P_G(ψ')` has full domain.

## Results

### Presentations on a prescribed torus (namespace `DynamicCommonLeviPresentations`)

**Definition `parabolicDataOnTorus`.** Let `r₀` be a compatible root presentation
(`ParabolicRootPresentation p₀ l₀ a`) with Levi model `l₀ ≫ p₀ = Z_G(χ)` (hypothesis `h₀`),
split component `a`, maximal split torus `i₀ : T₀ → G` and factorization `f₀` of `a` through
`T₀`. For a cocharacter `ψ` with `Z_G(ψ) = Z_G(χ)` it gives `ParabolicData χ ψ T a` whose
presentation has the same `T₀`, `i₀` and `f₀`. Construction:

1. `fixedLeviParabolicModel` gives a model of `P_G(ψ)` whose Levi is the centralizer scheme
   of `χ`; its unipotent radical is the dynamic unipotent subgroup of `ψ`, a geometric
   unipotent radical by `dynamicGeometricUnipotentRadical`.
2. `ψ` factors through the split component `a`
   (`IsSplitComponent.exists_cocharacter_factor_of_dynamicCentralizer`); its image `ξ` in
   `T₀` under `f₀` satisfies `ξ ≫ i₀ = ψ`.
3. `exists_generic_standardFace_realizing` refines `ξ` to a generic cocharacter `ν` of `T₀`
   whose simple-root face `simpleRootFace i₀ ν ξ` realizes `P_G(ψ)` and `Z_G(ψ)` as standard
   subgroups; `genericMinimalParabolic` gives the minimal parabolic of `ν`.

The definition `parabolicData` of the module `DynamicCommonLeviPresentations` chooses a
maximal split torus for each `ψ` separately. Two presentations built from one `r₀`
by `parabolicDataOnTorus` share the torus and therefore the Weyl-induced form, so their
threshold regions can be compared in one real space.

**Theorem `pos_iff_of_parabolicData`.** For `d : ParabolicData χ ψ T a` and a cocharacter
`ψ_T` of `T` with `ψ_T ≫ a ≫ Z_G(χ) = ψ`, a relative root `α` of `a ≫ d.l ≫ d.p` has positive
pairing with the presentation's split-component cocharacter `d.r.splitComponentCocharacter`
if and only if it has positive pairing with `ψ_T`. Proof: both sets of roots are the relative
roots of the unipotent radical of `P_G(ψ)`, by `subgroupRelativeRoots_radical` for the
presentation and `RelativeRoot.subgroupRelativeRoots_dynamicUnipotent` for `ψ_T`.

**Theorem `neg_iff_of_parabolicData`.** The same with negative pairings: apply
`pos_iff_of_parabolicData` to `−α`, a relative root by `parabolic_neg_mem_relativeRoots`.

### Thresholds for finite length (namespace `ActualCommonLeviV3`)

**Theorem `exists_threshold_mem_pairFullDomainRegion_of_finiteLength`.** The hypotheses are
those of `exists_threshold_mem_pairFullDomainRegion` (module
`ActualCommonLeviUnitaryThreshold`) with `A.IsAdmissible` and `A.HasFiniteLength` in place of
unitarizability: compatible root presentations `r`, `r'` of the source and target parabolics
on one Levi model and one split component, geometric unipotent radicals, a parabolic `Q` of
`−λ_{r'}` with radical `v`, realizations `s`, `s'`, and a finite relative Weyl group. The
conclusion: there is `R : ℝ` such that every `z` whose presentation character
`characterComparison χ ψ r s z` lies in `parabolicPointUnramifiedIntertwiningRegion r B n q v R`
is in `pairFullDomainRegion χ K hK ψ hψ ψ' A`, where `B` is the Weyl-induced form of `r`.

The proof is that of the unitary case with one change in the coefficient growth: matrix
coefficients of an admissible representation of finite length have moderate growth
(`rationalFiniteLengthModerateGrowth_of_coefficientGrowth rationalCoefficientModerateGrowth`,
transferred to the Levi of the presentation by `parabolicLevi_exists_coefficientGrowth`).
Admissibility and finite length move to the presentation's Levi points by
`representationOfEq_isAdmissible'` and `representationOfEq_hasFiniteLength'`. The rest:
`parabolicCharacterDecayInput_of_statements`, `parabolicOppositeConeDecay_of_characterDecay`,
`parabolicSquaredModulusInput_of_statements`,
`exists_region_convergence_domination_of_coneDecay` and `mem_pairFullDomainRegion`.

**Theorem `exists_threshold_mem_pairFullDomainRegion_of_data_finiteLength`.** For
`d₁ : ParabolicData χ ψ T a`, `d₂ : ParabolicData χ ψ' T a` and opposite data `o` of
`−λ_{d₂.r}`, there is `R` such that `parabolicUnramifiedIntertwiningRegion d₁.r B d₁.n o.q o.v R`
(a set of parameters of the centralizer scheme of `χ` itself) lies in
`pairFullDomainRegion χ K hK ψ hψ ψ' A`. Proof: the previous theorem, with
`characterComparison_parabolicData` to read the region on the parameters of `Z_G(χ)`.

### The triple domain

**Theorem `exists_isOpen_subset_tripleFullDomainRegion`.** Let `ψ₀`, `ψ₁`, `ψ₂` be cocharacters
with centralizer `Z_G(χ)` and `ψ₂ = ψ₀⁻¹` (hypothesis
`hinv : Dynamic.inverseCocharacter ψ₀ = ψ₂`). Assume `G(F) = P_G(ψ₀)(F) K` and
`G(F) = P_G(ψ₁)(F) K`, and let `A` be admissible of finite length. Then there is an open
nonempty set `D` of unramified parameters of `Z_G(χ)` with

```
D ⊆ pairFullDomainRegion χ K hK ψ₀ h₀ ψ₁ A,
D ⊆ pairFullDomainRegion χ K hK ψ₁ h₁ ψ₂ A,
D ⊆ pairFullDomainRegion χ K hK ψ₀ h₀ ψ₂ A.
```

Since `ψ₂` is any cocharacter equal to `ψ₀⁻¹`, the theorem applies both to `(ψ₀, ψ₁, ψ₀⁻¹)` and
to `(ψ⁻¹, ψ₁, ψ)` without a rewriting of `(ψ⁻¹)⁻¹`.

Proof as implemented:

1. Presentations. Choose a split component `a` of the centralizer scheme
   (`splitComponentStatement`), the presentation `d₀ = parabolicData … ψ₀` and
   `d₂ = parabolicData … ψ₀⁻¹`, and `d₁ = parabolicDataOnTorus … ψ₁` on the torus of `d₀`.
2. Thresholds. `exists_threshold_mem_pairFullDomainRegion_of_data_finiteLength` for the pairs
   `(d₀, d₁)`, `(d₁, d₂)`, `(d₀, d₂)` gives regions `D₁`, `D₂`, `D₃` with thresholds `R₁`, `R₂`,
   `R₃`, open by `isOpen_parabolicUnramifiedIntertwiningRegion`. Take `D = D₁ ∩ D₂ ∩ D₃`.
3. Root signs. Let `ψ₀_T` be a factorization of `ψ₀` through `a`; then `−ψ₀_T` factors
   `ψ₀⁻¹` (`MaximalSplitSubgroup.groupHom_neg_comp`). For a source presentation `r` and a
   target presentation `r'`, `mem_parabolicUnramifiedIntertwiningRegion` (module
   `ParabolicIntertwiningRegion`) says that `z` lies in the region with threshold `R` and
   form `B` exactly when `R < B(Re z, α)` for every relative root `α` that is positive on the
   source cocharacter `λ_r` and negative on the target cocharacter `λ_{r'}`. The pairs are
   `(d₀, d₁)` for `D₁`, `(d₁, d₂)` for `D₂` and `(d₀, d₂)` for `D₃`. The proof uses only one
   of the two signs for each region to show that every tested root lies in the set of relative
   roots positive on `ψ₀_T` (the relative roots of the three presentations are the same set,
   since their Levi models agree):
   - for `D₁`, the source sign `0 < ⟨α, λ_{d₀}⟩` gives `0 < ⟨α, ψ₀_T⟩` by
     `pos_iff_of_parabolicData`;
   - for `D₂` and `D₃`, the target sign `⟨α, λ_{d₂}⟩ < 0` gives `⟨α, −ψ₀_T⟩ < 0`, that is
     `0 < ⟨α, ψ₀_T⟩`, by `neg_iff_of_parabolicData` applied to `d₂` and `−ψ₀_T`.

   The other sign of each pair is not needed. Since `d₀` and `d₁` share their torus, their
   Weyl-induced forms agree, `B₀ = B₁`; `D₁` and `D₃` use `B₀` and `D₂` uses `B₁`.
4. A point. `rootThresholdRegion_nonempty_of_positivePairing` (with
   `weylInducedCharacterForm_nondegenerate`) gives `x` with `max R₁ (max R₂ R₃) < B₀(x, α)` for
   every root `α` positive on `ψ₀_T`. `exists_positiveImageCharacter_extension_of_injective`
   (with `rationalValuationImageMap_injective`) realizes `x` as the real part of a positive
   unramified character `w` of `Z_G(χ)`
   (`SplitTorus.normalizedRealPart_positiveCharacter`); then `w ∈ D`.

## Not proved here

This module does not prove the composition formula IV.1 (12) or IV.3 (1); it gives the common
convergence domains those proofs compose on.
