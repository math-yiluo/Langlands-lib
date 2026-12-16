import Langlands.Representation.Finite.CharacterTrace

/-! # Projection to a character space and the trace of each power -/

namespace Langlands.FiniteCharacter

universe w u v

variable {K : Type w} [Field K] {G : Type u} [Group G]
  {V : Type v} [AddCommGroup V] [Module K V]
  (ρ : Representation K G V) (χ : G →* Kˣ)

theorem mem_space {v : V} : v ∈ space ρ χ ↔ ∀ g, ρ g v = (χ g : K) • v :=
  LieKolchin.mem_weightSpace

/-- Each group operator acts on the output by its character value. -/
theorem projector_mem [Fintype G] (v : V) : projector ρ χ v ∈ space ρ χ := by
  apply (mem_space ρ χ).mpr
  intro h
  unfold projector
  rw [LinearMap.smul_apply, map_smul, smul_comm (χ h : K)]
  congr 1
  rw [LinearMap.sum_apply, map_sum, Finset.smul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
  change _ = ρ h (((χ (g * h) : K) • ρ (g * h)⁻¹) v)
  simp only [LinearMap.smul_apply, map_smul, mul_inv_rev,
    map_mul, Module.End.mul_apply, Units.val_mul, smul_smul]
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply, mul_comm]

theorem projector_isProj [CharZero K] [Fintype G] :
    LinearMap.IsProj (space ρ χ) (projector ρ χ) := by
  refine ⟨projector_mem ρ χ, fun v hv => ?_⟩
  have h : ∀ g : G, ((χ g : K) • ρ g⁻¹) v = v := by
    intro g
    rw [LinearMap.smul_apply, (mem_space ρ χ).mp hv, smul_smul, ← Units.val_mul,
      ← map_mul, mul_inv_cancel, map_one, Units.val_one, one_smul]
  have hcard : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [LinearMap.smul_apply] at h
  simp only [projector, LinearMap.smul_apply, LinearMap.sum_apply]
  simp only [h, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul,
    inv_mul_cancel₀ hcard, one_smul]

variable (σ : G ≃* G) (F : V ≃ₗ[K] V) (hχ : ∀ g, χ (σ g) = χ g)
  (hF : ∀ g v, F (ρ g v) = ρ (σ g) (F v))

theorem restrict_pow_apply (n : ℕ) (v : space ρ χ) :
    (((restrict ρ χ σ F hχ hF).toLinearMap ^ n) v : V) = (F.toLinearMap ^ n) (v : V) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ' F.toLinearMap, Module.End.mul_apply, Module.End.mul_apply]
    exact congrArg F ih

/-- Cycle the trace of the restricted power through the retraction and inclusion. -/
theorem trace_restrict_pow [CharZero K] [Fintype G] [FiniteDimensional K V] (n : ℕ) :
    LinearMap.trace K (space ρ χ) ((restrict ρ χ σ F hχ hF).toLinearMap ^ n) =
      (∑ g, (χ g : K) * LinearMap.trace K V (F.toLinearMap ^ n * ρ g⁻¹)) /
        (Fintype.card G : K) := by
  let p := (projector_isProj ρ χ).codRestrict
  let j := (space ρ χ).subtype
  have h : (restrict ρ χ σ F hχ hF).toLinearMap ^ n = p.comp ((F.toLinearMap ^ n).comp j) := by
    apply LinearMap.ext
    intro v
    change _ = p ((F.toLinearMap ^ n) (v : V))
    rw [← restrict_pow_apply ρ χ σ F hχ hF n v]
    exact ((projector_isProj ρ χ).codRestrict_apply_cod _).symm
  rw [h, LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  change LinearMap.trace K V (F.toLinearMap ^ n * projector ρ χ) = _
  simp only [projector, mul_smul_comm, Finset.mul_sum, map_smul, map_sum, smul_eq_mul,
    div_eq_mul_inv]
  rw [mul_comm, Finset.mul_sum]

theorem characterTrace : CharacterTraceStatement.{w,u,v} := by
  intro K _ _ G _ _ V _ _ _ ρ χ
  exact ⟨projector_isProj ρ χ, fun σ F hχ hF => trace_restrict_pow ρ χ σ F hχ hF⟩

end Langlands.FiniteCharacter
