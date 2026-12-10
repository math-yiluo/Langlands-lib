import Langlands.Representation.Archimedean.FiniteSubgroupCharacterExtensionStatement
import Langlands.Analysis.EndomorphismPowerBound
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Extending characters of finite subgroups of compact linear abelian groups -/

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.Archimedean

universe u v

private theorem complexCharacter_norm_eq_one {T : Type v} [Group T]
    [TopologicalSpace T] [CompactSpace T] (χ : T →* ℂˣ)
    (hχ : Continuous fun t => (χ t : ℂ)) (t : T) : ‖(χ t : ℂ)‖ = 1 := by
  obtain ⟨m, _, hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hχ.norm.continuousOn
  have hmpos : 0 < ‖(χ m : ℂ)‖ := norm_pos_iff.mpr (Units.ne_zero _)
  have hle (s : T) : ‖(χ s : ℂ)‖ ≤ 1 := by
    have h := hm (Set.mem_univ (s * m))
    change ‖(χ (s * m) : ℂ)‖ ≤ ‖(χ m : ℂ)‖ at h
    rw [map_mul, Units.val_mul, norm_mul] at h
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using h) hmpos
  apply (hle t).antisymm
  calc
    1 = ‖(χ (t * t⁻¹) : ℂ)‖ := by simp
    _ = ‖(χ t : ℂ)‖ * ‖(χ t⁻¹ : ℂ)‖ := by rw [map_mul, Units.val_mul, norm_mul]
    _ ≤ ‖(χ t : ℂ)‖ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hle t⁻¹) (norm_nonneg _)

private theorem separates_finite_order {A : Type u} [Ring A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    {T : Type v} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
    (ι : T →* Aˣ) (hι : Continuous ι) (hi : Function.Injective ι)
    (x : T) (hx : x ≠ 1) {n : ℕ} (hn : n ≠ 0) (hxn : x ^ n = 1) :
    ∃ χ : T →ₜ* Circle, χ x ≠ 1 := by
  let B := ℂ ⊗[ℝ] A
  let j : A →ₐ[ℝ] B := Algebra.TensorProduct.includeRight
  have hj : Function.Injective j := by
    refine Function.LeftInverse.injective (g := fun w : B =>
      TensorProduct.lid ℝ A ((Complex.reLm.rTensor A) w)) ?_
    intro a
    change TensorProduct.lid ℝ A ((Complex.reLm.rTensor A) (1 ⊗ₜ[ℝ] a)) = a
    simp [LinearMap.rTensor_tmul, Complex.reLm_coe]
  let ρ : Representation ℂ T B :=
    (Algebra.lmul ℂ B).toMonoidHom.comp
      (j.toMonoidHom.comp ((Units.coeHom A).comp ι))
  have hρ : Function.Injective ρ :=
    Algebra.lmul_injective.comp (hj.comp (Units.val_injective.comp hi))
  have hpow : (ρ x) ^ n = 1 := by rw [← map_pow, hxn, map_one]
  have hsemi : Module.End.IsSemisimple (ρ x) := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := Polynomial.X ^ n - Polynomial.C 1)
    · exact (Polynomial.separable_X_pow_sub_C (1 : ℂ) (by exact_mod_cast hn) one_ne_zero).squarefree
    · simp [hpow]
  obtain ⟨μ, hμ, hE⟩ : ∃ μ : ℂ, μ ≠ 1 ∧ Module.End.HasEigenvalue (ρ x) μ := by
    by_contra! h
    have hle : (⨆ c : ℂ, Module.End.eigenspace (ρ x) c) ≤ Module.End.eigenspace (ρ x) 1 := by
      refine iSup_le fun c => ?_
      by_cases hc : c = 1
      · rw [hc]
      · rw [show Module.End.eigenspace (ρ x) c = ⊥ from not_ne_iff.mp (h c hc)]
        exact bot_le
    rw [hsemi.iSup_eigenspace_eq_top] at hle
    apply hx (hρ ?_)
    rw [map_one]
    apply LinearMap.ext
    intro b
    have hb : b ∈ Module.End.eigenspace (ρ x) 1 := hle (Submodule.mem_top : b ∈ ⊤)
    simpa using Module.End.mem_eigenspace_iff.mp hb
  let E := Module.End.eigenspace (ρ x) μ
  let : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hE
  have hc (a b : T) : Commute (ρ a) (ρ b) := by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
  have hstable (t : T) (b : B) (hb : b ∈ E) : ρ t b ∈ E := by
    change b ∈ Module.End.eigenspace (ρ x) μ at hb
    change ρ t b ∈ Module.End.eigenspace (ρ x) μ
    rw [Module.End.mem_eigenspace_iff] at hb ⊢
    rw [← Module.End.mul_apply, (hc x t).eq, Module.End.mul_apply, hb, map_smul]
  let f (t : T) : Module.End ℂ E := (ρ t).restrict (hstable t)
  have hf (a b : T) : Commute (f a) (f b) := by
    refine LinearMap.ext fun w => Subtype.ext ?_
    change ((ρ a) * (ρ b)) w = ((ρ b) * (ρ a)) w
    rw [(hc a b).eq]
  obtain ⟨w, hw, hwf⟩ := EndomorphismBound.exists_common_eigenvector f hf
  have hw' : (w : B) ≠ 0 := fun h => hw (Subtype.ext h)
  obtain ⟨χ, hχ⟩ := EndomorphismBound.exists_character_of_forall_eigen ρ hw' (by
    intro t
    obtain ⟨c, hc'⟩ := hwf t
    exact ⟨c, congrArg Subtype.val hc'⟩)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hw'
  let coefficient : A →ₗ[ℝ] ℂ :=
    ((l.comp ((Algebra.lmul ℂ B).toLinearMap.flip (w : B))).restrictScalars ℝ).comp
      j.toLinearMap
  have hvalue (t : T) : coefficient (ι t : A) = (χ t : ℂ) := by
    change l (ρ t (w : B)) = _
    rw [hχ, map_smul, hl, smul_eq_mul, mul_one]
  have hcontinuous : Continuous fun t => (χ t : ℂ) := by
    simpa only [Function.comp_def, hvalue] using
      (IsModuleTopology.continuous_of_linearMap coefficient).comp (Units.continuous_val.comp hι)
  let ψ : T →ₜ* Circle :=
    { toFun := fun t => ⟨χ t, mem_sphere_zero_iff_norm.mpr
        (complexCharacter_norm_eq_one χ hcontinuous t)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by
        change (χ (a * b) : ℂ) = (χ a : ℂ) * (χ b : ℂ)
        rw [map_mul, Units.val_mul])
      continuous_toFun := hcontinuous.subtype_mk _ }
  refine ⟨ψ, fun heq => hμ ?_⟩
  have hxχ : (χ x : ℂ) = 1 := congrArg Subtype.val heq
  have hxw : ρ x (w : B) = μ • (w : B) := Module.End.mem_eigenspace_iff.mp w.property
  apply smul_left_injective ℂ hw'
  change μ • (w : B) = (1 : ℂ) • (w : B)
  rw [← hxw, hχ, hxχ]

/-- Continuous characters of a compact linear abelian group extend the characters
of each finite subgroup. -/
theorem finiteSubgroupCharacterExtension : FiniteSubgroupCharacterExtensionStatement.{u, v} := by
  intro A _ _ _ _ _ T _ _ _ _ ι hι hi F _ χ
  let restriction : Additive (T →ₜ* Circle) →+ AddChar (Additive F) ℂ :=
    { toFun := fun ψ => AddChar.toMonoidHomEquiv.symm
        (Circle.coeHom.comp (ψ.toMul.toMonoidHom.comp F.subtype))
      map_zero' := by ext a; rfl
      map_add' := by intro ψ₁ ψ₂; ext a; rfl }
  let χ₀ : AddChar (Additive F) ℂ := AddChar.toMonoidHomEquiv.symm (Circle.coeHom.comp χ)
  have hχ : χ₀ ∈ restriction.range := by
    by_contra h
    let q := QuotientAddGroup.mk' restriction.range
    have hq : q χ₀ ≠ 0 := fun hq => h ((QuotientAddGroup.eq_zero_iff _).mp hq)
    obtain ⟨η, hη⟩ := AddChar.exists_apply_ne_zero.mpr hq
    obtain ⟨a, ha⟩ := AddChar.doubleDualEmb_bijective.surjective (η.compAddMonoidHom q)
    have haχ : χ₀ a ≠ 1 := by
      have he := DFunLike.congr_fun ha χ₀
      exact he.trans_ne hη
    have ha0 : a ≠ 0 := fun e => haχ (e ▸ χ₀.map_zero_eq_one)
    have ha1 : ((a.toMul : F) : T) ≠ 1 := fun e => ha0 (Subtype.ext e)
    have hpow : ((a.toMul : F) : T) ^ Nat.card F = 1 := by
      change F.subtype a.toMul ^ Nat.card F = 1
      rw [← map_pow, pow_card_eq_one', map_one]
    obtain ⟨ψ, hψ⟩ := separates_finite_order ι hι hi _ ha1
      (Nat.card_pos (α := F)).ne' hpow
    have hqa : q (restriction (Additive.ofMul ψ)) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨_, rfl⟩
    have he := DFunLike.congr_fun ha (restriction (Additive.ofMul ψ))
    change (ψ (a.toMul : F) : ℂ) = η (q (restriction (Additive.ofMul ψ))) at he
    rw [hqa, η.map_zero_eq_one] at he
    exact hψ (Subtype.ext he)
  obtain ⟨ψ, hψ⟩ := hχ
  refine ⟨ψ.toMul, MonoidHom.ext fun a => Subtype.ext ?_⟩
  exact DFunLike.congr_fun hψ (Additive.ofMul a)

end Langlands.Archimedean
