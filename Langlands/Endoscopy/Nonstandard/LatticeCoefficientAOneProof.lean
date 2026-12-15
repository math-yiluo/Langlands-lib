import Langlands.Endoscopy.Nonstandard.LatticeCoefficientAOne
import Mathlib.Data.ZMod.QuotientGroup

/-! # The relative index for split A₁ with torus Levi -/

noncomputable section

namespace Langlands.Endoscopy.Nonstandard.AOne

private def gen : based.YQ := ratMap ℤ 1

private theorem full_lattice :
    invariantCoroots based (1 : Unit →* based.datum.Aut) Set.univ = AddSubgroup.zmultiples gen := by
  have h : Submodule.span ℤ (based.datum.coroot '' Set.univ) ⊓
      (⨅ γ : Unit, ((1 : Unit →* based.datum.Aut) γ).coweightEquiv.symm.toLinearMap.eqLocus
        LinearMap.id) = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro x
    have hy : (1 : based.datum.Aut).coweightEquiv = 1 := by ext; rfl
    refine ⟨?_, (Submodule.mem_iInf _).mpr fun _ => LinearMap.mem_eqLocus.mpr ?_⟩
    · have hone : (1 : ℤ) ∈ Submodule.span ℤ (datum.coroot '' Set.univ) :=
        Submodule.subset_span ⟨true, Set.mem_univ _, rfl⟩
      change (x : ℤ) ∈ Submodule.span ℤ (datum.coroot '' Set.univ)
      have hall (n : ℤ) : n ∈ Submodule.span ℤ (datum.coroot '' Set.univ) := by
        simpa only [zsmul_eq_mul, Int.cast_id, mul_one] using Submodule.smul_mem _ n hone
      exact hall x
    · change (1 : based.datum.Aut).coweightEquiv.symm x = x
      rw [hy]
      rfl
  unfold invariantCoroots
  dsimp only
  rw [h, Submodule.map_toAddSubgroup, Submodule.top_toAddSubgroup]
  exact (congrArg (AddSubgroup.map (ratMap ℤ).toAddMonoidHom) Int.zmultiples_one.symm).trans
    (AddMonoidHom.map_zmultiples _ _)

private theorem value_eq (ψ : Isogeny based based) :
    value ψ = relativeIndex (AddSubgroup.zmultiples gen) (AddSubgroup.zmultiples (ψ.push gen)) := by
  have hempty : invariantCoroots based (1 : Unit →* based.datum.Aut) ∅ = ⊥ := by
    simp [invariantCoroots]
  unfold value CommonAction.coefficient CommonAction.index CommonAction.transported
  dsimp only [action, torus]
  rw [full_lattice, AddMonoidHom.map_zmultiples, hempty, AddSubgroup.map_bot]
  simp [relativeIndex]

private theorem coprime_index {a b : ℕ} (h : a.Coprime b) :
    (AddSubgroup.zmultiples (a : ℤ)).relIndex (AddSubgroup.zmultiples (b : ℤ)) = a := by
  simpa only [h.gcd_eq_one, mul_one] using Int.relIndex_zmultiples_mul a b

private theorem value_of_ratio (ψ : Isogeny based based) (a b : ℕ) (h : a.Coprime b)
    (hb : (b : ℚ) ≠ 0) (hp : ψ.push gen = ((a : ℚ) / b) • gen) :
    value ψ = (a : ℚ) / b := by
  let f : ℤ →+ based.YQ := (b : ℚ)⁻¹ • (ratMap ℤ).toAddMonoidHom
  let e : based.YQ ≃ₗ[ℚ] ℚ := TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ
  have he (n : ℤ) : e (f n) = (b : ℚ)⁻¹ * n := by
    change e ((b : ℚ)⁻¹ • ratMap based.Y (show based.Y from n)) = _
    rw [map_smul]
    change (b : ℚ)⁻¹ * (n • (1 : ℚ)) = _
    simp
  have hf : Function.Injective f := by
    intro i j hij
    have heq := congrArg e hij
    rw [he, he, mul_right_inj' (inv_ne_zero hb)] at heq
    exact_mod_cast heq
  have heg : e gen = 1 := by
    change (1 : ℤ) • (1 : ℚ) = 1
    simp
  have fb : f b = gen := by
    apply e.injective
    rw [he, heg, Int.cast_natCast, inv_mul_cancel₀ hb]
  have fa : f a = ψ.push gen := by
    apply e.injective
    rw [he, hp, map_smul, heg, smul_eq_mul, mul_one, Int.cast_natCast, div_eq_mul_inv, mul_comm]
  have hmap (n : ℕ) := f.map_zmultiples (n : ℤ)
  rw [value_eq, ← show (AddSubgroup.zmultiples (b : ℤ)).map f = AddSubgroup.zmultiples gen by
        rw [hmap, fb],
      ← show (AddSubgroup.zmultiples (a : ℤ)).map f = AddSubgroup.zmultiples (ψ.push gen) by
        rw [hmap, fa], relativeIndex, AddSubgroup.relIndex_map_map_of_injective _ _ hf,
      AddSubgroup.relIndex_map_map_of_injective _ _ hf, coprime_index h, coprime_index h.symm]

/-- The identity and the two scalar maps have coefficients 1, 2 and 2/3. -/
theorem coefficient : CoefficientStatement := by
  refine ⟨?_, ?_, ?_⟩
  · rw [value_eq]
    change relativeIndex (AddSubgroup.zmultiples gen) (AddSubgroup.zmultiples gen) = 1
    simp [relativeIndex]
  · convert value_of_ratio (Isogeny.homothety based (Units.mk0 2 (by norm_num))) 2 1
      (by decide) (by norm_num) (by norm_num; rfl) using 1
    norm_num
  · exact value_of_ratio _ 2 3 (by decide) (by norm_num) (by norm_num; rfl)

end Langlands.Endoscopy.Nonstandard.AOne
