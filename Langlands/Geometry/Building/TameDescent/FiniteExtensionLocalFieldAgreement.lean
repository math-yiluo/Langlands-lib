import Langlands.Geometry.Building.TameDescent.GaloisAction

/-!
# Uniqueness of the local-field structure on a finite extension

This module proves `Langlands.Geometry.Building.FiniteExtensionLocalFieldAgreementStatement`:
a structure of nonarchimedean local field on a finite extension `l` of a nonarchimedean local
field `F` whose valuative relation restricts to that of `F` is the spectral structure of
`Langlands.LocalField.FiniteExtension`.

* `SpectralAgreement.eq_ofValuation_spectralValuation`: over a complete nontrivially normed
  ultrametric field `K`, a valuative relation on an algebraic extension `L` whose restriction to
  `K` is the order of the norm of `K` is the relation of the spectral valuation.
* `SpectralAgreement.topology_eq_of_isValuativeTopology`: two topologies that are both valuative
  for one valuative relation are equal.
* `finiteExtensionLocalFieldAgreement`: the published statement.
-/

noncomputable section

universe u

open ValuativeRel
open scoped NNReal

namespace Langlands.Geometry.Building

namespace SpectralAgreement

section Spectral

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (L : Type*) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] [ValuativeRel L]

/-- If the valuative relation of `L` restricts to the order of the norm of `K`, then every element
of spectral valuation at most `1` has valuation at most `1`. Such an element is integral over the
unit ball of `K` (`LocalGalois.spectral_integral`), which the hypothesis maps into the valuation
ring of `L`, and a valuation ring is integrally closed. -/
theorem vle_one_of_spectralValuation_le_one
    (hK : ∀ x y : K, algebraMap K L x ≤ᵥ algebraMap K L y ↔ ‖x‖ ≤ ‖y‖)
    {z : L} (hz : LocalGalois.spectralValuation K L z ≤ 1) : z ≤ᵥ 1 := by
  have hint : IsIntegral (LocalGalois.baseIntegers K) z :=
    LocalGalois.spectral_integral K L ⟨z, hz⟩
  let O := (valuation L).integer
  let φ : LocalGalois.baseIntegers K →+* O :=
    ((algebraMap K L).comp (LocalGalois.baseIntegers K).subtype).codRestrict O (by
      intro x
      have hx : ‖(x : K)‖ ≤ 1 := x.property
      change valuation L (algebraMap K L (x : K)) ≤ 1
      rw [← (valuation L).vle_one_iff, ← map_one (algebraMap K L), hK, norm_one]
      exact hx)
  have h := IsIntegral.map_of_comp_eq φ (RingHom.id L) (by ext x; rfl) hint
  exact (valuation L).vle_one_iff.mpr
    ((Valuation.integer.integers (valuation L)).mem_of_integral h)

/-- Under the same hypothesis, every element of spectral valuation less than `1` has valuation
less than `1`. Choose `c ∈ K` with `0 < ‖c‖ < 1` and `m` with `w(z)^m < ‖c‖` for the spectral
valuation `w`; then `w(z^m / c) ≤ 1`, so `z^m ≤ᵥ c <ᵥ 1`. -/
theorem vlt_one_of_spectralValuation_lt_one
    (hK : ∀ x y : K, algebraMap K L x ≤ᵥ algebraMap K L y ↔ ‖x‖ ≤ ‖y‖)
    {z : L} (hz : LocalGalois.spectralValuation K L z < 1) : z <ᵥ 1 := by
  obtain ⟨c, hc0, hc1⟩ := NormedField.exists_norm_lt_one K
  have hc0' : (0 : ℝ≥0) < ‖c‖₊ := hc0
  obtain ⟨m, hm⟩ := NNReal.exists_pow_lt_of_lt_one hc0' hz
  have hc : c ≠ 0 := norm_pos_iff.mp hc0
  have hcL : algebraMap K L c ≠ 0 := (map_ne_zero _).mpr hc
  have hwc : LocalGalois.spectralValuation K L (algebraMap K L c) = ‖c‖₊ :=
    NNReal.eq (spectralNorm_extends c)
  have h1 : z ^ m / algebraMap K L c ≤ᵥ 1 := by
    apply vle_one_of_spectralValuation_le_one K L hK
    rw [map_div₀, map_pow, hwc]
    exact div_le_one_of_le₀ hm.le zero_le
  have h2 : z ^ m ≤ᵥ algebraMap K L c := (div_vle_one_iff hcL).mp h1
  have h3 : ¬ (1 : L) ≤ᵥ algebraMap K L c := by
    intro h
    rw [← map_one (algebraMap K L), hK, norm_one] at h
    exact absurd hc1 (not_lt.mpr h)
  intro h
  have h4 : (1 : L) ≤ᵥ z ^ m := by simpa using pow_vle_pow h m
  exact h3 (vle_trans h4 h2)

/-- Under the same hypothesis, the valuation of `L` and the spectral valuation have the same
elements of valuation at most `1`. -/
theorem vle_one_iff_spectralValuation_le_one
    (hK : ∀ x y : K, algebraMap K L x ≤ᵥ algebraMap K L y ↔ ‖x‖ ≤ ‖y‖) (z : L) :
    z ≤ᵥ 1 ↔ LocalGalois.spectralValuation K L z ≤ 1 := by
  refine ⟨fun h => ?_, vle_one_of_spectralValuation_le_one K L hK⟩
  by_contra hw
  have hw' : 1 < LocalGalois.spectralValuation K L z := lt_of_not_ge hw
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hw'
  have hinv : LocalGalois.spectralValuation K L z⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hw'
  exact (inv_vlt_one hz0).mp (vlt_one_of_spectralValuation_lt_one K L hK hinv) h

/-- **The valuative relation extending the norm of a complete field is spectral.** Over a
complete nontrivially normed ultrametric field `K`, a valuative relation on an algebraic extension
`L` whose restriction to `K` is the order of the norm of `K` is the relation of the spectral
valuation `LocalGalois.spectralValuation K L`. -/
theorem eq_ofValuation_spectralValuation
    (hK : ∀ x y : K, algebraMap K L x ≤ᵥ algebraMap K L y ↔ ‖x‖ ≤ ‖y‖) :
    ‹ValuativeRel L› = ValuativeRel.ofValuation (LocalGalois.spectralValuation K L) := by
  have hequiv : (valuation L).IsEquiv (LocalGalois.spectralValuation K L) :=
    Valuation.isEquiv_iff_val_le_one.mpr fun {x} => by
      rw [← (valuation L).vle_one_iff]
      exact vle_one_iff_spectralValuation_le_one K L hK x
  ext x y
  exact ((valuation L).vle_iff_le).trans (hequiv x y)

end Spectral

/-- Two topologies on a ring that are both valuative for the same valuative relation are equal:
`IsValuativeTopology` prescribes the neighbourhoods of every point. -/
theorem topology_eq_of_isValuativeTopology {R : Type*} [Ring R] [ValuativeRel R]
    (t₁ t₂ : TopologicalSpace R) (h₁ : @IsValuativeTopology R _ _ t₁)
    (h₂ : @IsValuativeTopology R _ _ t₂) : t₁ = t₂ :=
  TopologicalSpace.ext_nhds fun x => Filter.ext fun s =>
    (@IsValuativeTopology.mem_nhds_iff R _ _ t₁ h₁ s x).trans
      (@IsValuativeTopology.mem_nhds_iff R _ _ t₂ h₂ s x).symm

end SpectralAgreement

open SpectralAgreement in
/-- **The local-field structure of a finite extension is the spectral one.** For a nonarchimedean
local field `F` and a finite extension `l/F`, a structure of nonarchimedean local field on `l`
whose valuative relation restricts to that of `F` has the valuative relation
`LocalField.FiniteExtension.valuativeRel F l` and the topology of the spectral norm
`LocalField.FiniteExtension.normedField F l`. -/
theorem finiteExtensionLocalFieldAgreement :
    FiniteExtensionLocalFieldAgreementStatement.{u} := by
  intro F _ _ _ _ l _ _ _ vl tl hl hext
  have hv : vl = LocalField.FiniteExtension.valuativeRel F l := by
    let := LocalGalois.localNormedField F
    let := LocalGalois.localNormedField_ultrametric F
    let := LocalGalois.localNormedField_complete F
    refine eq_ofValuation_spectralValuation F l fun x y => ?_
    rw [hext x y, LocalGalois.localNormedField_le F x y]
    exact (valuation F).vle_iff_le
  refine ⟨hv, ?_⟩
  have hs : @IsValuativeTopology l _ vl
      (LocalField.FiniteExtension.normedField F l).toNormedField.toUniformSpace.toTopologicalSpace := by
    rw [hv]
    exact (LocalField.FiniteExtension.isLocalField F l).toIsValuativeTopology
  exact topology_eq_of_isValuativeTopology tl _ hl.toIsValuativeTopology hs

end Langlands.Geometry.Building
