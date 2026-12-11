# Descent of twisted orbital integrals to a standard Levi

Let `D` be an unramified similitude datum over a characteristic-zero nonarchimedean local field
`F`, with multiplier algebra `L`, cyclic action `θ = D.action` on the upper similitude group
`G_L` and its restriction `D.leviAction P` to the scalar-extended standard Levi
`M_L = D.upper.standardLevi PL`, where `PL = D.upperLeviShape P`. Let `γ` be an element of the
base Levi that is regular semisimple in the base group, and `δ ∈ M_L` with
`D.IsLeviNormOf P γ δ`. This module proves the descent of the twisted orbital integral at `δ`
to the normalized twisted constant term (Labesse, Astérisque 257 (1999), pp. 90–91).

## The two twisted centralizers

- `mem_upperLevi_of_map_twistedCentralizer_eq`, `mem_twistedCentralizer_leviAction_iff`,
  `leviTwistedCentralizerEquiv`: when the twisted centralizer of `δ` in `G_L` is the image of its
  twisted centralizer in `M_L` (`map_twistedCentralizer_leviAction_eq`), the two are identified
  as topological groups by the inclusion of the Levi.
- `upperLeviInclusion P`: the inclusion of `M_L` into `G_L` as a continuous homomorphism.
- `det_id_sub_twistedLayerMap_ne_zero`: if the product over `r < n` of `|det_F(1 - Φ_r)|` is
  nonzero, every `1 - Φ_r` is invertible, `Φ_r` being the twisted layer map of `y ∈ M_L` on the
  `r`-th skew-adjoint layer. For `r < n` this is the product; for `r ≥ n` the layer is zero
  (`ringUpperBlocks_eq_bot_of_le`) and the determinant is one.

## The descent theorem

`twistedOrbitalIntegral_eq_inv_sqrt_mul_normalizedConstantTerm yS hy hk he γ δ hreg hN φ μH νH
hνH μA νA hνA hmap`: let `yS` be a unit of `L` with contracting powers, `algebraMap F L`
continuous, and the coefficient conjugation of the base model nontrivial (`he`). Let `μH`, `μA`
be right-invariant Haar measures on the twisted centralizers of `δ` in `G_L` and in `M_L` with
the same image in `G_L` (`hmap`), and `νH`, `νA` the compatible quotient measures for the
volume-one Haar measures `normalizedHaar` of `G_L` and `leviHaar PL` of `M_L`. Then for every
Schwartz–Bruhat function `φ` on `G_L`, with `φ_P = normalizedConstantTerm PL θ φ`:

- the twisted orbit function of `φ` at `δ` is `νH`-integrable;
- the twisted orbit function of `φ_P` at `δ` in `M_L` is `νA`-integrable;
- `O_{δθ}(φ) = |D_{G/M}(γ)|^{-1/2} · O^{M}_{δθ}(φ_P)`, where `|D_{G/M}(γ)|` is
  `D.base.relativeDiscriminantAbs P γ`.

Proof. The proof follows `orbitalIntegral_eq_inv_sqrt_mul_normalizedConstantTerm` of
`Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.Descent`, with the twist.

1. *Measures.* The volume-one Haar measure of `G_L` is the image of
   `leviHaar × parabolicRadicalHaar × Haar(K_L)` under `(a, u, k) ↦ a u k`
   (`normalizedHaar_eq_map_iwasawaMul`). By `quotientMeasure_eq_smul_map_product`, `νH` is the
   image of `νA × (Haar(N_L) × Haar(K_L))` under `([a], u, k) ↦ [a u k]`.
2. *Integrability on `G_L`.* The norm of `δ` is regular semisimple
   (`isRegularSemisimple_norm`), so the twisted orbit of `δ` is closed and the twisted orbit
   function is integrable (`integrable_twistedOrbitFunction` of
   `Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.TwistedOrbitClosed`).
3. *The fibre at `[a]`.* Let `y = a⁻¹ δ θ(a)`. The integrand at `(a, u, k)` is
   `φ(k⁻¹ · y · τ(θ(u)) · θ(k))`, where `τ(v) = α(v)⁻¹ v` for `α = Ad(y⁻¹) ∘ θ⁻¹`
   (`leviTwist`). Integrate over `N_L` first. `θ` preserves the Haar measure of `N_L`
   (`map_radicalAction`). The image of this measure under `τ` is `J(y)⁻¹` times it, with
   `J(y) = ∏_{r<n} |det_F(1 - Φ_r)|` (`map_twistedConjugationMap_leviTwist`). So the fibre
   integral is `J(y)⁻¹ ∫_{N_L} ∫_{K_L} φ(k⁻¹ y v θ(k))`, which is
   `J(y)⁻¹ δ_P(y)^{-1/2} φ_P(y)` by the definition of the normalized constant term
   (`integral_compactHaar`).
4. *The factors.* By `exists_orderedNorm_eq_of_isLeviNormOf`, the ordered norm of `y` is
   conjugate to the base change of `γ` by a block-diagonal unit. Hence
   `δ_P(y) = layerModulus P γ` (`ring_parabolicModulus_eq_layerModulus` with `k = F`, and
   `ringLayerModulus_eq_layerModulus`), and `J(y) = radicalJacobian P γ`
   (`prod_det_id_sub_twistedLayerMap_eq`). Since
   `|D_{G/M}(γ)| = layerModulus P γ · radicalJacobian P γ²` (`relativeDiscriminantAbs_eq_mul`)
   is positive (`relativeDiscriminantAbs_pos`), both factors are nonzero. Then
   `J(y)⁻¹ δ_P(y)^{-1/2} = |D_{G/M}(γ)|^{-1/2}`, and every `1 - Φ_r` is invertible
   (`det_id_sub_twistedLayerMap_ne_zero`).
5. *Conclusion.* Fubini for the integrable function on `νA × Haar(N_L) × Haar(K_L)` gives the
   integrability of the twisted orbit function of `φ_P`, and the identity.
