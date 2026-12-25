import Langlands.Stabilization.Descent.SplittingWeightedUnit
import Langlands.Endoscopy.Weighted.SemisimpleExtensionProof

/-! # Local weighted comparison and splitting at the unit -/

namespace Langlands.Stabilization.Descent

open Langlands.Endoscopy.Weighted.Unramified
open scoped TensorProduct Classical

universe u v w t s l z

variable {D : Type z} [AddCommGroup D] [Module ℂ D]

private theorem unramified_compare {r e : Module.Dual ℂ D}
    (h : UnramifiedUnitExpansion.{u,v,w,t,s,l,z} r e) : r = e := by
  rcases h with ⟨F, _, _, _, _, _, I, _, P, H, c, δ, hP, hH, hδ, hr, he⟩
  apply LinearMap.ext
  intro x
  rw [hr, he]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg ((c i : ℂ) * ·) ((semisimpleExtension.{u,v,w,t,w,s,l}).2 F I P hP i
    (H i) (hH i).1 (Classical.choice (hH i).2) _ (hδ i x)).symm

private theorem ramified_term_zero {r : Module.Dual ℂ D}
    (h : RamifiedUnitTerm.{u,v,z} r) : r = 0 := by
  rcases h with ⟨A, B, R, T, δ, C, _, χ, π, hχ, heig, hinv, hr⟩
  apply LinearMap.ext
  intro x
  rw [hr]
  change R.r (T.dualMap (δ x)) = 0
  by_contra hn
  apply hχ
  apply MonoidHom.ext
  intro g
  apply Units.ext
  change (χ g : ℂ) = 1
  apply mul_right_cancel₀ hn
  rw [one_mul]
  have h := congrArg R.r (heig g x)
  rw [map_smul, hinv, smul_eq_mul] at h
  exact h

private theorem ramified_zero {r : Module.Dual ℂ D}
    (h : RamifiedUnitExpansion.{u,v,w,z} r) : r = 0 := by
  rcases h with ⟨I, _, c, a, ha, hr⟩
  apply LinearMap.ext
  intro x
  rw [hr]
  apply Finset.sum_eq_zero
  intro i _
  rw [ramified_term_zero (ha i), LinearMap.zero_apply, mul_zero]

/-- The local comparisons pass to the finite tensor product by the two
splitting formulas, or by vanishing of a single factor. -/
theorem splittingWeightedUnit : SplittingWeightedUnitStatement.{u,v,w,t,s,l,z} := by
  intro U _ good L _ weight D A _ _ _ _ T r e R E hu hb hR hE
  have local_eq (v : U) (j : L v) : (good v → (r v j).comp (T v) = e v j) ∧
      (¬good v → (r v j).comp (T v) = 0) :=
    ⟨fun h => unramified_compare (hu v h j), fun h => ramified_zero (hb v h j)⟩
  refine ⟨local_eq, ?_, ?_⟩
  · intro hg
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change R (PiTensorProduct.map T (PiTensorProduct.tprod ℂ x)) = E (PiTensorProduct.tprod ℂ x)
    rw [PiTensorProduct.map_tprod, hR, hE hg]
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg ((weight j : ℂ) * ·)
    apply Finset.prod_congr rfl
    intro v _
    exact LinearMap.congr_fun ((local_eq v (j v)).1 (hg v)) (x v)
  · intro hbad
    obtain ⟨b, h⟩ := not_forall.mp hbad
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change R (PiTensorProduct.map T (PiTensorProduct.tprod ℂ x)) = 0
    rw [PiTensorProduct.map_tprod, hR]
    apply Finset.sum_eq_zero
    intro j _
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ b)
    exact LinearMap.congr_fun ((local_eq b (j b)).2 h) (x b)

end Langlands.Stabilization.Descent
