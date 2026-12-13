import Langlands.Covering.KazhdanPatterson.KPAdjustedCommutator
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceKernelGlobalizationProof

/-! # Extending the given Kazhdan–Patterson cocycle to a system in all ranks -/

noncomputable section

namespace Langlands.KazhdanPatterson.KPCommutatorData

open Covering.BrylinskiDeligne KTheory TypeAKernel

attribute [local instance] trivialCoefficientAction

variable {F A : Type} [Field F] [CommGroup A]

private theorem all_central (F : Type) [Field F] [Infinite F] (r : ℕ) :
    (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F) := by
  match r with
  | 0 =>
    rw [typeASteinbergProjection_eq_comp, MonoidHom.ker_comp_of_injective _ _
      (typeATorusQuotientProjection_injective F 0), SteinbergGroup.ker_toTorusDefectQuotient]
    apply Subgroup.normalClosure_le_normal
    intro z hz
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨α, _, _, _⟩ := hz
    exact (α.property (Fin.ext (by have hi := α.val.1.isLt; have hj := α.val.2.isLt; omega))).elim
  | 1 => exact (typeARankOneMatsumotoKernel F).1
  | r + 2 => exact TypeAKernel.ker_le_center (by omega)

/-- The two-coordinate embedding carries the defects at both roots of `SL₂`
to defects in `SL₃`. -/
private theorem rankOne_defect (α : TypeARoot 2) (a b : Fˣ) :
    rankOneHom F 0 (typeASteinbergDefect α a b).val = d F 0 a b := by
  obtain ⟨⟨i, j⟩, hij⟩ := α
  have hne : emb 0 i ≠ emb 0 j := fun h => hij (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
  refine Eq.trans ?_ (typeASteinbergDefect_val_eq_d (r := 0) ⟨(emb 0 i, emb 0 j), hne⟩ a b)
  simp only [typeASteinbergDefect, SteinbergGroup.torusDefect,
    SteinbergPresentationData.map_torusDefectWord, rankOneHom,
    SteinbergGroup.evaluate_rootGenerator, rankOneFamily]
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | rfl

private theorem rankOne_kernel :
    (typeASteinbergProjection 1 F).ker ≤
      (typeASteinbergProjection 2 F).ker.comap (rankOneHom F 0) := by
  rw [typeASteinbergProjection_eq_comp, MonoidHom.ker_comp_of_injective _ _
    (typeATorusQuotientProjection_injective F 1), SteinbergGroup.ker_toTorusDefectQuotient]
  apply Subgroup.normalClosure_le_normal
  intro z hz
  simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨α, a, b, rfl⟩ := hz
  change rankOneHom F 0 (typeASteinbergDefect α a b).val ∈ (typeASteinbergProjection 2 F).ker
  rw [rankOne_defect]
  exact d_mem_ker a b

private theorem characters [Infinite F] (S : SteinbergSymbol F A) (r : ℕ) :
    ∃ χ : (typeASteinbergProjection r F).ker →* A,
      ∀ α x y, χ (typeASteinbergDefect α x y) = S x y := by
  match r with
  | 0 => exact ⟨1, fun α _ _ => (α.property (Fin.ext (by
      have hi := α.val.1.isLt
      have hj := α.val.2.isLt
      omega))).elim⟩
  | 1 =>
    obtain ⟨χ, hχ⟩ := exists_typeASteinbergKernelHom (r := 0) S
    let j : (typeASteinbergProjection 1 F).ker →* (typeASteinbergProjection 2 F).ker :=
      ((rankOneHom F 0).comp (typeASteinbergProjection 1 F).ker.subtype).codRestrict _
        (fun z => rankOne_kernel z.property)
    refine ⟨χ.comp j, fun α x y => ?_⟩
    have he : j (typeASteinbergDefect α x y) = typeASteinbergDefect (TypeARoot.simple 0) x y :=
      Subtype.ext ((rankOne_defect α x y).trans
        (typeASteinbergDefect_val_eq_d (r := 0) (TypeARoot.simple 0) x y).symm)
    rw [MonoidHom.comp_apply, he, hχ]
  | _ + 2 => exact exists_typeASteinbergKernelHom S

variable [Infinite F] {H : Fˣ →* Fˣ →* A} {r : ℕ}
  (n : ℕ) (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hstein : ∀ a b : Fˣ, (a : F) + (b : F) = 1 → H⁻¹ a b = 1)
  (ψ : (typeASteinbergProjection r F).ker →* A)
  (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)

/-- Construct the system with the specified kernel character at rank `r`. -/
def extend (n : ℕ) (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hstein : ∀ a b : Fˣ, (a : F) + (b : F) = 1 → H⁻¹ a b = 1)
    (ψ : (typeASteinbergProjection r F).ker →* A)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) : KPCommutatorData H := by
  let S : SteinbergSymbol F A :=
    ⟨fun a b => H⁻¹ a b, fun a b c => by rw [map_mul, MonoidHom.mul_apply],
      fun a b c => map_mul _ _ _, hstein⟩
  let χ := fun m => (characters S m).choose
  refine ⟨n, hn, hA, hskew, all_central F, Function.update χ r ψ, ?_⟩
  intro m α x y
  by_cases h : m = r
  · subst m
    rw [Function.update_self]
    exact hψ α x y
  · rw [Function.update_of_ne h]
    exact (characters S m).choose_spec α x y

theorem extend_cocycle
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F)) :
    (extend n hn hA hskew hstein ψ hψ).cocycle r = steinbergKPCocycle hc ψ n hn hA H 0 := by
  simp only [cocycle, extend, Function.update_self]

end Langlands.KazhdanPatterson.KPCommutatorData
