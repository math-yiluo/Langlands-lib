import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakCasselmanCoefficient
import Langlands.Representation.Exponents.SplitComponentComparison

/-! # The weak projection under restriction of central characters -/

noncomputable section

namespace Langlands.HarishChandraSchwartz

variable {M : Type*} [Group M] [TopologicalSpace M] [NonarchimedeanGroup M]
  [WeaklyLocallyCompactSpace M] {A B : Type*} [CommGroup A] [CommGroup B]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  (j : A →* M) (hj : ∀ a, j a ∈ Subgroup.center M)
  (ρ : Representation ℂ M V)

private theorem selectedWeightPart_le_of_comp (hρ : IsSmooth ρ) (f : B →* A)
    {P : (A →* ℂˣ) → Prop} {Q : (B →* ℂˣ) → Prop}
    (hP : ∀ χ, IsGeneralizedEigencharacter (ρ.comp j) χ → P χ → Q (χ.comp f)) :
    (selectedWeightPart ρ j hj P).toSubmodule ≤
      (selectedWeightPart ρ (j.comp f) (fun b => hj (f b)) Q).toSubmodule := by
  rw [selectedWeightPart_toSubmodule, selectedWeightPart_toSubmodule]
  refine iSup_le fun χ => iSup_le fun hχ => ?_
  by_cases h : generalizedWeightSpace ρ j χ hj = ⊥
  · rw [h]
    exact bot_le
  · have he := (generalizedWeightSpace_ne_bot_iff j χ hj hρ).mp h
    exact (generalizedWeightSpace_le_comp ρ j hj hρ f χ).trans
      (le_iSup₂_of_le (χ.comp f) (hP χ he hχ) le_rfl)

variable (hρ : IsAdmissible ρ) (f : B →* A)
  (hunit : ∀ χ, IsGeneralizedEigencharacter (ρ.comp j) χ →
    ((∀ a, ‖(χ a : ℂ)‖ = 1) ↔ ∀ b, ‖(χ (f b) : ℂ)‖ = 1))

include hunit in
/-- Restriction which detects unitarity of every exponent preserves the
unitary projection on each vector. -/
theorem unitaryWeightProjection_apply_comp (v : V) :
    (unitaryWeightProjection (j.comp f) (fun b => hj (f b)) ρ hρ v : V) =
      (unitaryWeightProjection j hj ρ hρ v : V) := by
  let U := unitaryWeightPart j hj ρ
  let N := nonunitaryWeightPart j hj ρ
  let U' := unitaryWeightPart (j.comp f) (fun b => hj (f b)) ρ
  let N' := nonunitaryWeightPart (j.comp f) (fun b => hj (f b)) ρ
  let hc := isCompl_unitaryWeightPart j hj ρ hρ
  let hc' := isCompl_unitaryWeightPart (j.comp f) (fun b => hj (f b)) ρ hρ
  have hU : U.toSubmodule ≤ U'.toSubmodule :=
    selectedWeightPart_le_of_comp j hj ρ hρ.1 f
      (P := fun χ => ∀ a, ‖(χ a : ℂ)‖ = 1) (Q := fun χ => ∀ b, ‖(χ b : ℂ)‖ = 1)
      (fun χ hχ => (hunit χ hχ).mp)
  have hN : N.toSubmodule ≤ N'.toSubmodule :=
    selectedWeightPart_le_of_comp j hj ρ hρ.1 f
      (P := fun χ => ¬ ∀ a, ‖(χ a : ℂ)‖ = 1) (Q := fun χ => ¬ ∀ b, ‖(χ b : ℂ)‖ = 1)
      (fun χ hχ hn h => hn ((hunit χ hχ).mpr h))
  let v₀ := unitaryWeightProjection j hj ρ hρ v
  let v₁ := subrepresentationProjection N U hc.symm v
  have he : (v₀ : V) + (v₁ : V) = v := subrepresentationProjection_add U N hc v
  change (subrepresentationProjection U' N' hc' v : V) = (v₀ : V)
  rw [subrepresentationProjection_apply]
  calc
    _ = U'.toSubmodule.projection N'.toSubmodule hc' ((v₀ : V) + (v₁ : V)) :=
      congrArg (U'.toSubmodule.projection N'.toSubmodule hc') he.symm
    _ = _ := by
      rw [map_add, Submodule.projection_apply_of_mem_left hc' (hU v₀.property),
        Submodule.projection_apply_of_mem_right hc' (hN v₁.property), add_zero]

include hρ hunit in
/-- The two unitary subrepresentations have the same underlying submodule
when the restricted characters detect unitarity. -/
theorem unitaryWeightPart_comp_toSubmodule_eq :
    (unitaryWeightPart (j.comp f) (fun b => hj (f b)) ρ).toSubmodule =
      (unitaryWeightPart j hj ρ).toSubmodule := by
  let U := unitaryWeightPart j hj ρ
  let N := nonunitaryWeightPart j hj ρ
  let U' := unitaryWeightPart (j.comp f) (fun b => hj (f b)) ρ
  let N' := nonunitaryWeightPart (j.comp f) (fun b => hj (f b)) ρ
  let hc := isCompl_unitaryWeightPart j hj ρ hρ
  let hc' := isCompl_unitaryWeightPart (j.comp f) (fun b => hj (f b)) ρ hρ
  ext v
  have he := unitaryWeightProjection_apply_comp j hj ρ hρ f hunit v
  constructor
  · intro hv
    change (subrepresentationProjection U' N' hc' v : V) = _ at he
    rw [subrepresentationProjection_apply, Submodule.projection_apply_of_mem_left hc' hv] at he
    rw [he]
    exact (unitaryWeightProjection j hj ρ hρ v).property
  · intro hv
    change _ = (subrepresentationProjection U N hc v : V) at he
    rw [subrepresentationProjection_apply, Submodule.projection_apply_of_mem_left hc hv] at he
    rw [← he]
    exact (unitaryWeightProjection (j.comp f) (fun b => hj (f b)) ρ hρ v).property

/-- Identifying selected weights on the same vectors preserves the action
of the ambient group. -/
def unitaryWeightRestrictionEquiv :
    (unitaryWeightPart (j.comp f) (fun b => hj (f b)) ρ).toRepresentation.Equiv
      (unitaryWeightPart j hj ρ).toRepresentation := by
  let U := unitaryWeightPart j hj ρ
  let U' := unitaryWeightPart (j.comp f) (fun b => hj (f b)) ρ
  have h : U' = U := Subrepresentation.toSubmodule_injective
    (unitaryWeightPart_comp_toSubmodule_eq j hj ρ hρ f hunit)
  exact Eq.ndrec (motive := fun S => U'.toRepresentation.Equiv S.toRepresentation)
    (Representation.Equiv.refl U'.toRepresentation) h

variable (c : A)
  (hpoint : ∀ χ, IsGeneralizedEigencharacter (ρ.comp j) χ →
    (‖(χ c : ℂ)‖ = 1 ↔ ∀ a, ‖(χ a : ℂ)‖ = 1))

include hj hρ hpoint in
/-- If one central point detects unitary exponents, the weak part of any
coefficient along its powers is the weak part for the full central action. -/
theorem weakPart_zpowersHom_eq_of_unitary_detection (ℓ : V →ₗ[ℂ] ℂ) (v : V) :
    weakPart (zpowersHom M (j c)) (fun m => ℓ (ρ m v)) =
      weakPart j (fun m => ℓ (ρ m v)) := by
  let f := zpowersHom A c
  have hf : j.comp f = zpowersHom M (j c) := by
    apply MonoidHom.ext
    intro n
    simp [f]
  have hd : ∀ χ, IsGeneralizedEigencharacter (ρ.comp j) χ →
      ((∀ a, ‖(χ a : ℂ)‖ = 1) ↔ ∀ b, ‖(χ (f b) : ℂ)‖ = 1) := by
    intro χ hχ
    refine ⟨fun h b => h (f b), fun h => (hpoint χ hχ).mp ?_⟩
    simpa [f] using h (Multiplicative.ofAdd (1 : ℤ))
  rw [← hf, weakPart_coefficient_eq_unitaryWeightProjection (j.comp f) (fun b => hj (f b)) ρ hρ ℓ v,
    weakPart_coefficient_eq_unitaryWeightProjection j hj ρ hρ ℓ v]
  funext m
  rw [unitaryWeightProjection_apply_comp j hj ρ hρ f hd v]

end Langlands.HarishChandraSchwartz
