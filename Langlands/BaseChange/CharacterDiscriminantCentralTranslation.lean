import Langlands.BaseChange.EllipticCharacterCentralProduct
import Langlands.BaseChange.WeylIntegrationData

/-! # Central translation of the discriminant-weighted character -/

namespace Langlands.BaseChange

open JacquetLanglands

universe u uV

/-- The Weyl discriminant is unchanged by multiplication by a central element. -/
theorem weylDiscriminant_center_mul {F : Type u} [Field F] {n : ℕ}
    (z : Subgroup.center (GeneralLinear n F)) (g : GeneralLinear n F) :
    weylDiscriminant ((z : GeneralLinear n F) * g) = weylDiscriminant g := by
  have hz : (z : GeneralLinear n F) ∈ (GeneralLinear.scalar (n := n)).range := by
    simpa only [GeneralLinear.scalar, ← Matrix.GeneralLinearGroup.center_eq_range_scalar]
      using z.property
  obtain ⟨a, ha⟩ := hz
  have had : linearAdjoint ((z : GeneralLinear n F) * g) = linearAdjoint g := by
    apply LinearMap.ext
    intro x
    have hcomm : Commute ((z : GeneralLinear n F) : Matrix (Fin n) (Fin n) F)
        (g.val * x * g⁻¹.val) := by
      rw [← ha, Matrix.GeneralLinearGroup.coe_scalar]
      exact Matrix.scalar_commute _ (Commute.all _) _
    have hcancel : (z : GeneralLinear n F).val * (z : GeneralLinear n F)⁻¹.val = 1 :=
      (z : GeneralLinear n F).val_inv
    calc
      _ = (z : GeneralLinear n F).val * (g.val * x * g⁻¹.val) *
          (z : GeneralLinear n F)⁻¹.val := by
        simp only [linearAdjoint_apply, Units.val_mul, mul_inv_rev, mul_assoc]
      _ = _ := by
        rw [hcomm.eq, mul_assoc, hcancel, mul_one, linearAdjoint_apply]
  simp only [weylDiscriminant, had]

/-- A central translation that acts as a scalar multiplies the discriminant-weighted norm
of a local character value by the norm of that scalar. -/
def CharacterDiscriminantCentralTranslationStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ),
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (GeneralLinear n F) V) (hρ : IsAdmissible ρ)
      (z : Subgroup.center (GeneralLinear n F)) (g : GeneralLinear n F) (a b : ℂ),
      (∀ v : V, ρ z v = a • v) → HasCharacterValue ρ hρ g b →
      HasCharacterValue ρ hρ ((z : GeneralLinear n F) * g) (a * b) ∧
        ‖a * b‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
          (weylDiscriminant ((z : GeneralLinear n F) * g))) =
          ‖a‖ * (‖b‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g)))

/-- Central translation scales local character values and preserves the Weyl discriminant. -/
theorem characterDiscriminantCentralTranslation :
    CharacterDiscriminantCentralTranslationStatement.{u, uV} := by
  intro F _ _ _ _ n V _ _ ρ hρ z g a b hz hb
  let := LocalFieldTopology.generalLinear_t2Space F n
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  exact ⟨hasCharacterValue_mul_left_of_scalar hb hz, by
    rw [weylDiscriminant_center_mul, norm_mul, mul_assoc]⟩

private theorem mem_center_of_rank_le_one {F : Type u} [Field F] {n : ℕ}
    (hn : n ≤ 1) (g : GeneralLinear n F) : g ∈ Subgroup.center (GeneralLinear n F) := by
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl
  · rw [show g = 1 from Subsingleton.elim _ _]
    exact one_mem _
  · exact mem_center_generalLinear_one F g

/-- For ranks zero and one, every character value of a square-integrable representation
has the same discriminant-weighted norm wherever it exists. In particular it is bounded. -/
theorem squareIntegrableCharacterDiscriminantBound_of_rank_le_one
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (hn : n ≤ 1) :
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (GeneralLinear n F) V) (hρ : IsSquareIntegrable ρ),
      ∃ C : ℝ, ∀ (g : GeneralLinear n F) (b : ℂ), HasCharacterValue ρ hρ.isAdmissible g b →
        ‖b‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g)) ≤ C := by
  intro V _ _ ρ hρ
  let := LocalFieldTopology.generalLinear_t2Space F n
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let := centralQuotientMeasurableSpace F n
  let := centralQuotientBorelSpace F n
  obtain ⟨μ, hμ⟩ := exists_isHaarMeasure_centralQuotient F n
  obtain ⟨χ, _⟩ := (hρ μ).2
  by_cases he : ∃ b, HasCharacterValue ρ hρ.isAdmissible 1 b
  · obtain ⟨b, hb⟩ := he
    refine ⟨‖b‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
      (weylDiscriminant (1 : GeneralLinear n F))), fun g c hc => ?_⟩
    let z : Subgroup.center (GeneralLinear n F) := ⟨g, mem_center_of_rank_le_one hn g⟩
    obtain ⟨hval, hnorm⟩ := characterDiscriminantCentralTranslation F n ρ hρ.isAdmissible
      z 1 (χ.character z) b (χ.acts z) hb
    have hcg : HasCharacterValue ρ hρ.isAdmissible g ((χ.character z : ℂ) * b) := by
      simpa [z] using hval
    rw [hc.unique hcg]
    simpa [z, χ.norm_eq_one z] using hnorm.le
  · refine ⟨0, fun g c hc => (he ?_).elim⟩
    let z : Subgroup.center (GeneralLinear n F) := ⟨g, mem_center_of_rank_le_one hn g⟩
    refine ⟨(χ.character z⁻¹ : ℂ) * c, ?_⟩
    simpa [z] using hasCharacterValue_mul_left_of_scalar hc (χ.acts z⁻¹)

end Langlands.BaseChange
