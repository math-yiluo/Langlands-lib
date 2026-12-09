import Langlands.HarmonicAnalysis.EulerPoincare.TorusDegree
import Langlands.HarmonicAnalysis.CompactOpenAnnihilatorProof
import Langlands.HarmonicAnalysis.Bicharacter.SelfDual

/-! # The conductor exponent of an additive character

For a nontrivial unitary additive character `ψ` of a nonarchimedean local field `F`, the set of
`x` with `ψ(x 𝒪_F) = 1` is a fractional ideal `𝔭^c`; the integer `c` is the conductor exponent.
-/

noncomputable section

open ValuativeRel Langlands.CentralDivision

namespace Langlands.HarmonicAnalysis.EulerPoincare

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- For nonzero `a` and `b`, comparison of valuations is the reverse comparison of orders. -/
theorem valuation_le_valuation_iff_ordK {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    valuation F a ≤ valuation F b ↔ ordK F b ≤ ordK F a := by
  rw [ordK, ordK, neg_le_neg_iff,
    WithZero.log_le_log (valueGroupWithZeroIsoInt_ne_zero ha) (valueGroupWithZeroIsoInt_ne_zero hb)]
  exact (map_le_map_iff (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F)).symm

/-- A nonzero element is integral exactly when its order is nonnegative. -/
theorem mem_integer_iff_ordK {a : F} (ha : a ≠ 0) : a ∈ 𝒪[F] ↔ 0 ≤ ordK F a := by
  rw [Valuation.mem_integer_iff, ← map_one (valuation F),
    valuation_le_valuation_iff_ordK ha one_ne_zero, ordK_one]

theorem ordK_inv {a : F} (ha : a ≠ 0) : ordK F a⁻¹ = -ordK F a := by
  have h := ordK_mul (inv_ne_zero ha) ha
  rw [inv_mul_cancel₀ ha, ordK_one] at h
  omega

/-- Every integer is the order of a nonzero element. -/
theorem exists_ordK_eq (k : ℤ) : ∃ x : F, x ≠ 0 ∧ ordK F x = k := by
  obtain ⟨x, hx⟩ := ValuativeRel.valuation_surjective
    ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).symm (WithZero.exp (-k)))
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    have h := congrArg (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F) hx
    simp at h
    exact WithZero.exp_ne_zero h.symm
  refine ⟨x, hx0, ?_⟩
  rw [ordK, hx]
  simp

/-- **The conductor exponent.** For a unitary additive character `ψ` there is an integer `c` such
that `ψ(x y) = 1` for all `y ∈ 𝒪_F` exactly when `x = 0` or `ord x ≥ c`. -/
theorem exists_additiveConductor (ψ : UnitaryAdditiveCharacter F) :
    ∃ c : ℤ, ∀ x : F, (∀ y ∈ 𝒪[F], ψ (x * y) = 1) ↔ (x = 0 ∨ c ≤ ordK F x) := by
  classical
  let A : Set F := {x | ∀ y ∈ 𝒪[F], ψ (x * y) = 1}
  have hmulA : ∀ x ∈ A, ∀ r ∈ 𝒪[F], x * r ∈ A := fun x hx r hr y hy => by
    rw [mul_assoc]
    exact hx _ (mul_mem hr hy)
  have h0 : (0 : F) ∈ A := fun y _ => by
    rw [zero_mul]
    exact AddChar.map_zero_eq_one _
  obtain ⟨s, hs⟩ : ∃ s : Fˣ, {x : F | valuation F x ≤ valuation F (s : F)} ⊆ A := by
    have hnhds := annihilator_mem_nhds_zero ψ (Valuation.integer (valuation F)).toAddSubgroup
      (IsNonarchimedeanLocalField.isCompact_closedBall F 1)
    obtain ⟨s, hs⟩ := exists_setOf_valuation_le_subset hnhds
    refine ⟨s, fun x hx y hy => ?_⟩
    have h := hs hx y hy
    rw [UnitaryAdditiveCharacter.complex_apply, mul_comm, Circle.coe_eq_one] at h
    exact h
  obtain ⟨z, hz⟩ : ∃ z : F, ψ z ≠ 1 := by
    by_contra h
    push Not at h
    exact ψ.nontrivial (DFunLike.ext _ _ fun x => (h x).trans (AddChar.one_apply x).symm)
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hz (AddChar.map_zero_eq_one _)
  have hbdd : ∀ x ∈ A, x ≠ 0 → ordK F z < ordK F x := by
    intro x hx hx0
    by_contra hle
    push Not at hle
    apply hz
    have hr : x⁻¹ * z ∈ 𝒪[F] := by
      rw [mem_integer_iff_ordK (mul_ne_zero (inv_ne_zero hx0) hz0),
        ordK_mul (inv_ne_zero hx0) hz0, ordK_inv hx0]
      omega
    have h := hx _ hr
    rwa [← mul_assoc, mul_inv_cancel₀ hx0, one_mul] at h
  obtain ⟨c, ⟨x₀, hx₀A, hx₀0, hx₀c⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun k => ∃ x ∈ A, x ≠ 0 ∧ ordK F x = k)
    ⟨ordK F z, fun k ⟨x, hx, hx0, hk⟩ => hk ▸ (hbdd x hx hx0).le⟩
    ⟨ordK F (s : F), s, hs (le_refl (valuation F (s : F))), s.ne_zero, rfl⟩
  refine ⟨c, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · by_cases hx0 : x = 0
    · exact Or.inl hx0
    · exact Or.inr (hmin _ ⟨x, hx, hx0, rfl⟩)
  · by_cases hx0 : x = 0
    · rw [hx0]
      exact h0
    rcases hx with hx | hx
    · exact absurd hx hx0
    have hr : x₀⁻¹ * x ∈ 𝒪[F] := by
      rw [mem_integer_iff_ordK (mul_ne_zero (inv_ne_zero hx₀0) hx0),
        ordK_mul (inv_ne_zero hx₀0) hx0, ordK_inv hx₀0, hx₀c]
      omega
    have h := hmulA x₀ hx₀A _ hr
    rwa [← mul_assoc, mul_inv_cancel₀ hx₀0, one_mul] at h

/-- The conductor exponent `c(ψ)` of a unitary additive character: `ψ(x 𝒪_F) = 1` exactly when
`x ∈ 𝔭^{c(ψ)}`. -/
def additiveConductorExp (ψ : UnitaryAdditiveCharacter F) : ℤ :=
  (exists_additiveConductor ψ).choose

theorem additiveConductorExp_spec (ψ : UnitaryAdditiveCharacter F) (x : F) :
    (∀ y ∈ 𝒪[F], ψ (x * y) = 1) ↔ (x = 0 ∨ additiveConductorExp ψ ≤ ordK F x) :=
  (exists_additiveConductor ψ).choose_spec x

/-- A character of conductor `𝒪_F` has conductor exponent `0`. -/
theorem additiveConductorExp_eq_zero (ψ : UnitaryAdditiveCharacter F)
    (h : ∀ x : F, (∀ y ∈ 𝒪[F], ψ (x * y) = 1) ↔ x ∈ 𝒪[F]) : additiveConductorExp ψ = 0 := by
  apply le_antisymm
  · have h1 := (additiveConductorExp_spec ψ 1).mp ((h 1).mpr (one_mem _))
    rw [ordK_one] at h1
    exact h1.resolve_left one_ne_zero
  · obtain ⟨x, hx0, hx⟩ := exists_ordK_eq (F := F) (additiveConductorExp ψ)
    have h1 := (h x).mp ((additiveConductorExp_spec ψ x).mpr (Or.inr hx.ge))
    rw [mem_integer_iff_ordK hx0, hx] at h1
    exact h1

end Langlands.HarmonicAnalysis.EulerPoincare
