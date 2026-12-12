import Langlands.BaseChange.Unitary.SimilitudeChartTorusHaar
import Langlands.Global.AdelicFunctoriality.NormReduction

/-! # Chart multipliers of order zero are scalar norms

See `SimilitudeChartNormUnits.md`.
-/

noncomputable section

set_option autoImplicit false

open ValuativeRel Langlands.ClassFieldTheory.Local Langlands.LocalClassField

namespace Langlands.BaseChange.Unitary

section Local

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {B : Type*} [Field B] [ValuativeRel B] [TopologicalSpace B] [IsNonarchimedeanLocalField B]
  [Algebra K B] [FiniteDimensional K B]

/-- In a finite extension of nonarchimedean local fields that preserves the normalized valuation,
every unit of order zero of the base is the norm of a unit of order zero. -/
theorem exists_norm_eq_of_ord_eq_zero
    (hv : ∀ x : K, (LocalFieldData.ofInstances B).discreteValuation (algebraMap K B x) =
      (LocalFieldData.ofInstances K).discreteValuation x)
    (u : Kˣ) (hu : (LocalFieldData.ofInstances K).ord (u : K) = 0) :
    ∃ b : Bˣ, (LocalFieldData.ofInstances B).ord (b : B) = 0 ∧
      Algebra.norm K (b : B) = (u : K) := by
  have hcont : Continuous (algebraMap K B) :=
    Langlands.LocalFieldRingHom.continuous_ringHom (algebraMap K B)
  have := discreteValuation_compatible B
  have := discreteValuation_compatible K
  have : ValuativeExtension K B := ⟨fun a b => by
    rw [Valuation.Compatible.vle_iff_le (v := (LocalFieldData.ofInstances B).discreteValuation),
      Valuation.Compatible.vle_iff_le (v := (LocalFieldData.ofInstances K).discreteValuation),
      hv, hv]⟩
  have he : localRamificationFactor K B = 1 := by
    have h1 : normalizedUnitOrder B (.ofMul (Units.map (algebraMap K B) (localUniformizer K))) =
        normalizedUnitOrder K (.ofMul (localUniformizer K)) := by
      change -WithZero.log ((LocalFieldData.ofInstances B).discreteValuation
          (algebraMap K B (localUniformizer K : K))) =
        -WithZero.log ((LocalFieldData.ofInstances K).discreteValuation (localUniformizer K : K))
      rw [hv]
    unfold localRamificationFactor
    rw [h1, normalizedUnitOrder_localUniformizer]
    rfl
  have hord : normalizedUnitOrder K (.ofMul u) = 0 := hu
  have hmem : u ∈ normSubgroup K B := by
    rw [mem_normSubgroup_iff_of_localUnramified K B hcont he u, hord]
    exact dvd_zero _
  obtain ⟨b, hb⟩ := hmem
  refine ⟨b, ?_, congrArg Units.val hb⟩
  have h := normalizedUnitOrder_norm_of_unramified K B hcont he b
  rw [hb, hord] at h
  have hf : (Module.finrank K B : ℤ) ≠ 0 := by
    have := Module.finrank_pos (R := K) (M := B)
    omega
  exact (mul_eq_zero.mp h.symm).resolve_left hf

end Local

section Chart

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*}
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} (D : SimilitudeChartDatum (F₀ := F₀) F n)

namespace SimilitudeChartDatum

/-- Every unit of order zero of `F₀` is the common norm of a unit of order zero in every
component of the common cyclic algebra. -/
theorem exists_commonNorm_eq (u : F₀ˣ) (hu : (LocalFieldData.ofInstances F₀).ord (u : F₀) = 0) :
    ∃ s : D.extension.Lˣ, D.extension.HasConstantOrd s 0 ∧ D.commonNorm s = u := by
  classical
  have := Fintype.ofFinite D.extension.I
  obtain ⟨j₀⟩ : Nonempty D.extension.I := inferInstance
  obtain ⟨b, hb0, hbN⟩ := exists_norm_eq_of_ord_eq_zero (K := F₀) (B := D.extension.B j₀)
    (fun x => D.extension.unramified j₀ x) u hu
  let s : D.extension.Lˣ := MulEquiv.piUnits.symm (Pi.mulSingle j₀ b)
  have hs (j : D.extension.I) : (s : D.extension.L) j =
      ((Pi.mulSingle (M := fun j => (D.extension.B j)ˣ) j₀ b j : (D.extension.B j)ˣ) :
        D.extension.B j) := rfl
  refine ⟨s, fun j => ?_, Units.ext ?_⟩
  · rw [hs]
    by_cases hj : j = j₀
    · subst hj
      rw [Pi.mulSingle_eq_same]
      exact hb0
    · rw [Pi.mulSingle_eq_of_ne hj, Units.val_one, LocalFieldData.ord_one]
  · change Algebra.norm F₀ (s : D.extension.L) = (u : F₀)
    rw [Langlands.Global.AdelicFunctoriality.norm_pi F₀ D.extension.I D.extension.B,
      Fintype.prod_eq_single j₀ fun j hj => by rw [hs, Pi.mulSingle_eq_of_ne hj, Units.val_one,
        map_one], hs, Pi.mulSingle_eq_same, hbN]

/-- A common scalar of order zero in every component is a multiplier of every extension
group. -/
theorem scalarsₑ_mem_Bₑ [NeZero n] (s : D.extension.Lˣ) (hs : D.extension.HasConstantOrd s 0) :
    D.scalarsₑ s ∈ D.Bₑ := by
  refine (D.mem_Bₑ_iff _).2 fun i => ?_
  obtain ⟨h1, h2⟩ := (D.extension.ord_eq_zero_iff_hasCompactPowers s).mp hs
  have hc : Continuous (D.scalarRingHomₑ i).toMonoidHom := D.continuous_scalarRingHomₑ i
  have ht : (D.relative i).extension.HasConstantOrd (D.scalarsₑ s i) 0 := by
    refine ((D.relative i).extension.ord_eq_zero_iff_hasCompactPowers _).mpr ⟨?_, ?_⟩
    · rw [D.scalarsₑ_apply]
      exact h1.map _ hc
    · rw [← Pi.inv_apply, ← map_inv, D.scalarsₑ_apply]
      exact h2.map _ hc
  obtain ⟨z, -, -, -, hz⟩ := (D.relative i).upper.exists_central_of_valuation_eq_one
    (D.scalarsₑ s i) (((D.relative i).valuation_upper_scalar_eq_one_iff _).mpr ht)
  exact ⟨z, hz⟩

/-- The multiplier orders of the scalar norms of the extension chart multipliers. -/
def normOrdLattice (c : ChartMultiplierConstraint) : Subgroup (Multiplicative (I → ℤ)) :=
  ((D.Qₑ c).map D.scalarNorm).map D.multiplierOrdHom₀

/-- An ordinary chart multiplier of order zero is the scalar norm of an extension chart
multiplier. -/
theorem mem_map_scalarNorm_of_multiplierOrd₀_eq_zero [Nonempty I] [NeZero n]
    (c : ChartMultiplierConstraint) {v : D.A₀} (hv : v ∈ D.Q₀ c)
    (hord : D.multiplierOrd₀ v = 0) : v ∈ (D.Qₑ c).map D.scalarNorm := by
  cases c with
  | one =>
    have h : v ∈ (⊥ : Subgroup D.A₀) := hv.2
    rw [Subgroup.mem_bot.mp h]
    exact Subgroup.one_mem _
  | common =>
    obtain ⟨u, rfl⟩ : v ∈ D.scalars₀.range := hv.2
    obtain ⟨i₀⟩ : Nonempty I := inferInstance
    have hu0 : (u : F₀) ≠ 0 := u.ne_zero
    have hi : (LocalFieldData.ofInstances (F i₀)).ord (algebraMap F₀ (F i₀) u) = 0 :=
      congrFun hord i₀
    rw [ofInstances_ord_eq_zero_iff ((map_ne_zero _).mpr hu0)] at hi
    have hle : valuation F₀ (u : F₀) ≤ 1 :=
      Langlands.LocalFieldRingHom.valuation_le_one_of_map (algebraMap F₀ (F i₀)) hi.le
    have hle' : valuation F₀ (u : F₀)⁻¹ ≤ 1 := by
      refine Langlands.LocalFieldRingHom.valuation_le_one_of_map (algebraMap F₀ (F i₀)) ?_
      rw [map_inv₀, map_inv₀, hi, inv_one]
    have hval : valuation F₀ (u : F₀) = 1 := by
      rw [map_inv₀] at hle'
      exact le_antisymm hle ((inv_le_one₀ (zero_lt_iff.mpr
        ((valuation F₀).ne_zero_iff.mpr hu0))).mp hle')
    obtain ⟨s, hs, hsN⟩ := D.exists_commonNorm_eq u ((ofInstances_ord_eq_zero_iff hu0).mpr hval)
    refine ⟨D.scalarsₑ s, ⟨D.scalarsₑ_mem_Bₑ s hs, s, rfl⟩, ?_⟩
    rw [D.scalarNorm_scalarsₑ, hsN]

/-- An ordinary chart point whose multiplier orders are those of a scalar norm of an extension
chart multiplier satisfies the scalar norm condition. -/
theorem scalarNormCondition_of_mem_normOrdLattice [Nonempty I] [NeZero n]
    (c : ChartMultiplierConstraint) (γ : D.J₀ c)
    (h : D.multiplierOrdHom₀ (D.ν₀ γ.val) ∈ D.normOrdLattice c) :
    D.ScalarNormCondition c γ := by
  obtain ⟨q, hq, hqγ⟩ := h
  have hQ : D.ν₀ γ.val ∈ D.Q₀ c := ⟨⟨γ.val, rfl⟩, γ.property⟩
  have hq₀ : q ∈ D.Q₀ c := D.map_scalarNorm_Qₑ_le c hq
  have hv : q⁻¹ * D.ν₀ γ.val ∈ D.Q₀ c := (D.Q₀ c).mul_mem ((D.Q₀ c).inv_mem hq₀) hQ
  have hord : D.multiplierOrd₀ (q⁻¹ * D.ν₀ γ.val) = 0 := by
    have h1 : D.multiplierOrdHom₀ (q⁻¹ * D.ν₀ γ.val) = 1 := by
      rw [map_mul, map_inv, hqγ, inv_mul_cancel]
    simpa using h1
  have h2 := D.mem_map_scalarNorm_of_multiplierOrd₀_eq_zero c hv hord
  have h3 := ((D.Qₑ c).map D.scalarNorm).mul_mem hq h2
  rwa [mul_inv_cancel_left] at h3

end SimilitudeChartDatum

end Chart

end Langlands.BaseChange.Unitary
