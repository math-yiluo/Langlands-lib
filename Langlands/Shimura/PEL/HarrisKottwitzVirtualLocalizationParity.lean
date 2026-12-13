import Langlands.ClassFieldTheory.Global.QuadraticIdeleNormObstruction
import Langlands.ClassFieldTheory.Global.PrescribedTensorNormClasses
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.LocalGlobalArtinCompatibility.Factorization

/-! # A common scalar for local quadratic tensor norms -/

noncomputable section

open NumberField GlobalClassFieldTheory.Reciprocity
open scoped TensorProduct
open Langlands.Global

namespace Langlands.ClassFieldTheory.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
variable {F : Type u} [Field F] [NumberField F]

/-- The idèle supported at the specified place in the `Global.Place` coordinates. -/
def injectPlace : (v : Place F) → (placeCompletion F v)ˣ →* IdeleGroup F
  | .inl v => IdeleGroup.infinitePlaceIdele v
  | .inr v => IdeleGroup.finitePlaceIdele v

/-- Component of an idèle in the actual completion at a `Global.Place`. -/
def projectPlace : (v : Place F) → IdeleGroup F →* (placeCompletion F v)ˣ
  | .inl v => IdeleGroup.infiniteComponent v
  | .inr v => IdeleGroup.finiteComponent v

theorem project_inject_place (v : Place F) (x : (placeCompletion F v)ˣ) :
    projectPlace v (injectPlace v x) = x := by
  cases v with
  | inl v => exact IdeleGroup.infinitePlaceIdele_infiniteComponent_same v x
  | inr v => exact IdeleGroup.finitePlaceIdele_finiteComponent_same v x

theorem project_inject_other (v w : Place F) (x : (placeCompletion F w)ˣ) (h : v ≠ w) :
    projectPlace v (injectPlace w x) = 1 := by
  rcases v with v | v <;> rcases w with w | w
  · exact IdeleGroup.infinitePlaceIdele_infiniteComponent_of_ne w v x (fun e => h (congrArg _ e))
  · exact IdeleGroup.finitePlaceIdele_infiniteComponent _ _ _
  · exact IdeleGroup.infinitePlaceIdele_finiteComponent _ _ _
  · exact IdeleGroup.finitePlaceIdele_finiteComponent_of_ne w v x (fun e => h (congrArg _ e))

variable (L : Type u) [Field L] [NumberField L] [Algebra F L] [Algebra.IsQuadraticExtension F L]

private local instance : FiniteDimensional F L :=
  .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)

private local instance : IsAbelianGalois F L where
  is_comm := ⟨fun x y => (IsCyclic.commGroup (α := L ≃ₐ[F] L)).mul_comm x y⟩

theorem quadratic_place_kernel (v : Place F) (x : (placeCompletion F v)ˣ) :
    quadraticIdeleNormObstruction F L (injectPlace v x) = 1 ↔
    ∃ z : (placeCompletion F v ⊗[F] L)ˣ, Algebra.norm (placeCompletion F v) z.val = x.val := by
  have hu : (∃ z : (placeCompletion F v ⊗[F] L)ˣ, Algebra.norm (placeCompletion F v) z.val = x.val) ↔
      x ∈ (Units.map (Algebra.norm (placeCompletion F v) : (placeCompletion F v ⊗[F] L) →* _)).range :=
    ⟨fun ⟨z, hz⟩ => ⟨z, Units.ext hz⟩, fun ⟨z, hz⟩ => ⟨z, congrArg Units.val hz⟩⟩
  rw [hu]
  rcases v with v | v
  · change arithmeticGlobalNormResidueMonoidHom F L (IdeleGroup.infinitePlaceIdeleClass v x) = 1 ↔ _
    rw [arithmeticGlobalNormResidueMonoidHom_apply, inv_eq_one, globalNormResidueMonoidHom_eq_one_iff]
    exact infinitePlaceIdeleClass_mem_ideleClassNorm_range_iff (K := F) (L := L) v x
  · change arithmeticGlobalNormResidueMonoidHom F L (IdeleGroup.finitePlaceIdeleClass v x) = 1 ↔ _
    rw [arithmeticGlobalNormResidueMonoidHom_apply, inv_eq_one]
    have he := DFunLike.congr_fun
      (globalNormResidueMonoidHom_comp_finitePlaceIdeleClass (K := F) (L := L) v) x
    change globalNormResidueMonoidHom F L (IdeleGroup.finitePlaceIdeleClass v x) = chosenFinitePlaceArtinMonoidHom (K := F) (L := L) v x at he
    rw [he, chosenFinitePlaceArtinMonoidHom_eq_one_iff_chosenLocalNorm,
      ← finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup (K := F) (L := L) v]
    rfl

open scoped Classical in
/-- Evenly many failures of local norm membership in a finitely supported family
are removed by multiplication by one common field element. -/
theorem exists_scalar_tensorNorm_of_even
    (x : ∀ v : Place F, (placeCompletion F v)ˣ) (S : Finset (Place F))
    (hS : ∀ v, v ∉ S → x v = 1)
    (h : Even (∑ v ∈ S, if ∃ z : (placeCompletion F v ⊗[F] L)ˣ,
      Algebra.norm (placeCompletion F v) z.val = (x v).val then 0 else 1 : ℕ)) :
    ∃ d : Fˣ, ∀ v : Place F, ∃ z : (placeCompletion F v ⊗[F] L)ˣ,
      Algebra.norm (placeCompletion F v) z.val =
        algebraMap F (placeCompletion F v) (d : F) * (x v).val := by
  classical
  let a := ∏ v ∈ S, injectPlace v (x v)
  have he (v : Place F) : projectPlace v a = x v := by
    dsimp only [a]
    rw [map_prod, Finset.prod_eq_single v]
    · exact project_inject_place v _
    · exact fun w _ hw => project_inject_other v w _ (Ne.symm hw)
    · intro hv
      rw [hS v hv, map_one, map_one]
  have hsign : quadraticIdeleNormSign F L a = 1 := by
    dsimp only [a]
    rw [map_prod]
    refine Eq.trans ?_ (h.neg_one_pow (α := ℂ))
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    change (if quadraticIdeleNormObstruction F L (injectPlace v (x v)) = 1 then (1 : ℂ) else -1) = _
    simp only [quadratic_place_kernel L v (x v)]
    split <;> simp
  have ha : quadraticIdeleNormObstruction F L a = 1 := by
    change (if quadraticIdeleNormObstruction F L a = 1 then (1 : ℂ) else -1) = 1 at hsign
    split at hsign
    · assumption
    · norm_num at hsign
  obtain ⟨k, y, hy⟩ := (quadraticIdeleNormObstruction_eq_one_iff F L a).mp ha
  have hn : IdeleGroup.principalIdele F k⁻¹ * a ∈ (RelativeIdeleGroup.norm F L).range := by
    let e := relativeIdeleBaseChangeMulEquiv (K := F) (L := L)
    refine ⟨e.symm y, ?_⟩
    rw [← IdeleGroup.norm_relativeIdeleBaseChangeMulEquiv, e.apply_symm_apply, hy,
      ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  obtain ⟨hi, hf⟩ := (mem_relativeIdeleNorm_range_iff_localTensorNorms _).mp hn
  refine ⟨k⁻¹, fun v => ?_⟩
  rw [← he]
  cases v with
  | inl v =>
    obtain ⟨z, hz⟩ := hi v
    have hz' := congrArg Units.val hz
    rw [map_mul, Units.val_mul, IdeleGroup.infiniteComponent_principalIdele] at hz'
    exact ⟨z, hz'⟩
  | inr v =>
    obtain ⟨z, hz⟩ := hf v
    have hz' := congrArg Units.val hz
    rw [map_mul, Units.val_mul, IdeleGroup.finiteComponent_principalIdele] at hz'
    exact ⟨z, hz'⟩

end Langlands.ClassFieldTheory.Global
