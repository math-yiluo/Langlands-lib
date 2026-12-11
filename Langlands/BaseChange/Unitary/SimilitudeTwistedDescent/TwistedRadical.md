# The cyclic action on the unipotent radical

Let `D` be an unramified similitude datum over a characteristic-zero nonarchimedean local field
`F`, with multiplier algebra `L`, cyclic action `θ = D.action` on the upper similitude group
`G_L`, and entrywise action `D.matrixAction` on the upper matrix algebra `R_L`. Let `P` be a
standard Levi shape of the base model, `PL = D.upperLeviShape P` its scalar extension, `M_L` the
standard Levi and `N_L = D.upper.parabolicRadical PL` the unipotent radical.

In the descent of twisted orbital integrals (Labesse, Astérisque 257 (1999), pp. 90–91), the
Iwasawa decomposition `g = a u k` turns `g⁻¹ δ θ(g)` into `k⁻¹ u⁻¹ y θ(u) θ(k)` with
`y = a⁻¹ δ θ(a) ∈ M_L`. Substituting `v = θ(u)`, the map `u ↦ y⁻¹ u⁻¹ y θ(u)` becomes the
displacement `v ↦ α(v)⁻¹ v` of the automorphism `α = Ad(y⁻¹) ∘ θ⁻¹`. This module provides the
facts about `θ` and `α` on `N_L` used in that computation.

## Conjugation

- `conjHomeomorph x`: the conjugation `g ↦ x g x⁻¹` of a topological group, as an automorphism
  of topological groups.

## The action on the radical filtration

- `matrixUnit_action_sub_one`, `matrixUnit_action_symm_val`: the matrix of `θ(g)` minus one is
  `θ` applied to the matrix of `g` minus one, and the matrix of `θ⁻¹(g)` is `θ⁻¹` of the matrix
  of `g`.
- `action_mem_ringRadicalFiltration_iff`: `θ(g)` lies in the `r`-th step of
  `ringRadicalFiltration PL` if and only if `g` does. The step is defined by the support of the
  matrix minus one, and `θ` and `θ⁻¹` preserve supports that depend only on the base component
  (`matrixAction_mem_ringSupportSubmodule`, `matrixAction_symm_mem_ringSupportSubmodule`).
- `action_mem_parabolicRadical_iff`: the case `r = 0`, by `ringRadicalFiltration_zero`.
- `ringLayerVector_action_symm`: the layer vector of `θ⁻¹(g)` is `θ⁻¹` of the layer vector of
  `g`. The layer projection `ringLayerPart` is a support projection, which commutes with `θ⁻¹`
  (`matrixAction_symm_ringSupportProj`).

## The action on the radical and its Haar measure

- `radicalAction P`: `θ` restricted to `N_L`, an automorphism of topological groups;
  `radicalAction_val` computes it.
- `action_mem_K_iff_of_period`: `θ(g)` lies in the hyperspecial subgroup `K_L` if and only if `g` does;
  one direction is `action_mem_K`, the other follows from `θ⁻¹ = θ^{d-1}`
  (`action_symm_eq_pow`).
- `map_radicalAction`: **`θ` preserves the Haar measure `parabolicRadicalHaar PL` of `N_L`.**
  The measure gives the integral points `N_L ∩ K_L` volume one
  (`parabolicRadicalHaar_level`), and `θ` maps these points onto themselves, so its Haar
  character is one (`mulEquivHaarChar_smul_preimage`, `mulEquivHaarChar_smul_map`).

## The twisted automorphism of a Levi element

For `y ∈ M_L`:

- `leviTwist P y = α`, the automorphism `g ↦ y⁻¹ θ⁻¹(g) y` of `G_L` (`leviTwist_apply`).
- `leviTwist_mem_iff`, `leviTwist_mem_parabolicRadical_iff`: `α` preserves every step of the
  radical filtration, since `θ⁻¹` does and `y⁻¹` normalizes each step
  (`mem_normalizer_ringRadicalFiltration`).
- `ringLayerVector_leviTwist`: the layer vector of `α(g)` is the twisted layer map
  `twistedLayerMap (matrix of y) = Ad(y⁻¹) ∘ θ⁻¹` applied to that of `g`
  (`ringLayerVector_conj`, `ringLayerVector_action_symm`).
- `twistedLayerMap_mem_ringSkewLayerScalars`: this map preserves the skew-adjoint layers over
  `F` (`twistedLayerMap_mem_ringSkewLayer`).
- `map_twistedConjugationMap_leviTwist yS hy hk y hT μ`: **for a Haar measure `μ` on `N_L`, the
  image of `μ` under `v ↦ α(v)⁻¹ v` is `(∏_{r<n} |det_F(1 - Φ_r)|)⁻¹ • μ`**, where `Φ_r` is the
  twisted layer map on the `r`-th skew-adjoint layer. Here `yS` is a unit of `L` with
  contracting powers, `algebraMap F L` is continuous, and every `1 - Φ_r` is invertible (`hT`).
  This is `ring_map_twistedConjugationMap_of_layers` of
  `Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.RingJacobian` with `k = F`, transported
  from the first filtration step to `N_L` along `ringRadicalFiltration_zero`.

## The norm at a twisted conjugate

- `mem_ringDiagUnits_of_leviSubgroup`: a unit whose components are block diagonal (in the Levi
  subgroups of the block shapes of `PL`) lies in `ringDiagUnits PL`, by
  `mem_leviSubgroup_iff_offBlock_eq_zero`.
- `exists_orderedNorm_eq_of_isLeviNormOf`: if `D.IsLeviNormOf P γ δ` and `m ∈ M_L`, the ordered
  norm of the matrix of `m⁻¹ δ θ(m)` is `c⁻¹ · bc(γ) · c` for some `c ∈ ringDiagUnits PL`,
  where `bc = D.ambientExtend`. With `h` the block-diagonal unit of `IsLeviNormOf`
  (`h · bc(γ) · h⁻¹ = N(δ)`) and `N(m⁻¹ δ θ(m)) = m⁻¹ N(δ) m` (`norm_twistedConj`), take
  `c = h⁻¹ · m`. This is the hypothesis of `ringLayerModulus_eq_layerModulus` and
  `prod_det_id_sub_twistedLayerMap_eq` in
  `Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.TwistedFactors`.
