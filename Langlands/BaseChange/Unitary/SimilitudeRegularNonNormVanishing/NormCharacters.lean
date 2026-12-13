import Langlands.BaseChange.Unitary.SimilitudeRegularNonNormVanishing.IntegralNorms
import Langlands.BaseChange.Unitary.SimilitudeChartNormVanishing
import Langlands.BaseChange.Unitary.SimilitudeLocalConjugacy

/-! # Characters of the quotient by cocentre norms -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The determinant and multiplier are both one on the upper unitriangular radical. -/
theorem cocentreProjection_eq_one_of_mem_N [NeZero n] {u : C.G} (hu : u ∈ C.N) :
    C.cocentreProjection u = 1 := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change (C.linearMatrix u).val.det = 1
    have h := hu
    change (∀ i j : Fin n, j < i → (C.linearMatrix u).val i j = 0) ∧
      (∀ i, (C.linearMatrix u).val i i = 1) at h
    rw [Matrix.det_of_isUpperTriangular h.1]
    exact Finset.prod_eq_one fun i _ => h.2 i
  · exact C.multiplier_eq_one_of_mem_N hu

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)

/-- Every cocentre point outside the norm subgroup is detected by a complex character
of the quotient. -/
theorem exists_normTrivialCharacter_ne_one {p : D.base.cocentre} (hp : ¬ D.IsCocentreNorm p) :
    ∃ χ : D.base.cocentre →* ℂˣ, D.IsNormTrivialCharacter χ ∧ χ p ≠ 1 := by
  obtain ⟨χ, hχ, hχp⟩ := exists_character_ne_one D.cocentreNormSubgroup
    (fun h => hp ((D.mem_cocentreNormSubgroup p).mp h))
  exact ⟨χ, fun q hq => hχ q ((D.mem_cocentreNormSubgroup q).mpr hq), hχp⟩

private theorem discreteValuation_of_mem_compact_subgroup {G B : Type*}
    [Group G] [TopologicalSpace G] [Field B] (T : LocalFieldData B)
    (K : Subgroup G) (hK : IsCompact (K : Set G)) (f : G →* B)
    (hf : @Continuous G B _ T.topology f) {g : G} (hg : g ∈ K) :
    T.discreteValuation (f g) = 1 := by
  let : TopologicalSpace B := T.topology
  have h (x : G) (hx : x ∈ K) : T.discreteValuation (f x) ≤ 1 :=
    (T.mem_integers_iff_discreteValuation_le_one _).mp
      ((HasCompactPowers.iff_mem_integers T _).mp
        ((show HasCompactPowers x from ⟨K, hK, fun j => K.pow_mem hx j⟩).map f hf))
  refine (h g hg).antisymm ?_
  calc
    1 = T.discreteValuation (f g) * T.discreteValuation (f g⁻¹) := by
      rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
    _ ≤ T.discreteValuation (f g) * 1 := by
      gcongr
      exact h g⁻¹ (K.inv_mem hg)
    _ = _ := mul_one _

/-- The hyperspecial level has integral image in the cocentre. -/
theorem isIntegralCocentrePoint_of_mem_K [NeZero n] {g : D.base.G} (hg : g ∈ D.base.K.subgroup) :
    D.IsIntegralCocentrePoint (D.base.cocentreProjection g) := by
  constructor
  · intro w
    let f := (Pi.evalRingHom D.base.unitary.B w).toMonoidHom.comp
      ((Units.coeHom D.base.M).comp D.base.determinant)
    have hf : Continuous f :=
      (continuous_apply w).comp
        (Units.continuous_val.comp
          (Matrix.GeneralLinearGroup.continuous_det.comp D.base.continuous_linearMatrix))
    exact discreteValuation_of_mem_compact_subgroup (D.base.unitary.localData w)
      D.base.K.subgroup D.base.K.isCompact f hf hg
  · let f := (Units.coeHom F).comp D.base.multiplier
    exact discreteValuation_of_mem_compact_subgroup (LocalFieldData.ofInstances F)
      D.base.K.subgroup D.base.K.isCompact f
      (Units.continuous_val.comp D.base.continuous_multiplier) hg

theorem normTrivialCharacter_apply_K [NeZero n] {χ : D.base.cocentre →* ℂˣ}
    (hχ : D.IsNormTrivialCharacter χ) {g : D.base.G} (hg : g ∈ D.base.K.subgroup) :
    χ (D.base.cocentreProjection g) = 1 :=
  hχ _ (D.isCocentreNorm_of_integral (D.isIntegralCocentrePoint_of_mem_K hg))

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
