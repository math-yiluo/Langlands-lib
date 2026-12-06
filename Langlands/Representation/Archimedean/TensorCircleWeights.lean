import Langlands.Representation.Archimedean.ExteriorPowerCircleWeights
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Tensor products and circle weights -/

noncomputable section

open scoped BigOperators TensorProduct
open Module

set_option autoImplicit false

namespace Langlands.Archimedean

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {α : Circle → Module.End ℂ V} {β : Circle → Module.End ℂ W}
variable {ι : Type*}

private theorem basisCoord_comp_circle (b : Basis ι ℂ V) (w : ι → ℤ)
    (hb : ∀ i, b i ∈ circleWeightSpace α (w i)) (i : ι) (z : Circle) :
    (b.coord i).comp (α z) = ((z : ℂ) ^ w i) • b.coord i := by
  classical
  refine b.ext fun j => ?_
  rw [LinearMap.comp_apply, (mem_circleWeightSpace.mp (hb j)) z, map_smul,
    LinearMap.smul_apply]
  by_cases h : j = i
  · subst j
    rfl
  · simp [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm h)]

/-- In the coordinates of a weight basis of the first factor, the weight `m` space of
the tensor product has one coordinate in weight `m - w i` of the second factor per index. -/
def tensorCircleWeightSpaceEquivPi [Fintype ι] (b : Basis ι ℂ V) (w : ι → ℤ)
    (hb : ∀ i, b i ∈ circleWeightSpace α (w i)) (m : ℤ) :
    circleWeightSpace (fun z => TensorProduct.map (α z) (β z)) m ≃ₗ[ℂ]
      ((i : ι) → circleWeightSpace β (m - w i)) := by
  classical
  let e : V ⊗[ℂ] W ≃ₗ[ℂ] (ι → W) :=
    TensorProduct.equivFinsuppOfBasisLeft b ≪≫ₗ Finsupp.linearEquivFunOnFinite ℂ W ι
  have hact (z : Circle) (i : ι) (x : V ⊗[ℂ] W) :
      e (TensorProduct.map (α z) (β z) x) i = (z : ℂ) ^ w i • β z (e x i) := by
    induction x using TensorProduct.inductionOn with
    | tmul v y =>
      change TensorProduct.equivFinsuppOfBasisLeft b (TensorProduct.map (α z) (β z) (v ⊗ₜ y)) i =
        (z : ℂ) ^ w i • β z (TensorProduct.equivFinsuppOfBasisLeft b (v ⊗ₜ y) i)
      simp only [TensorProduct.map_tmul, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
        ← Basis.coord_apply, ← LinearMap.comp_apply (b.coord i) (α z),
        basisCoord_comp_circle b w hb, LinearMap.smul_apply, map_smul, smul_eq_mul, mul_smul]
    | add x y hx hy =>
      simp only [map_add, Pi.add_apply, hx, hy, smul_add]
  have hmem (x : V ⊗[ℂ] W) : x ∈ circleWeightSpace (fun z => TensorProduct.map (α z) (β z)) m ↔
      ∀ i, e x i ∈ circleWeightSpace β (m - w i) := by
    rw [mem_circleWeightSpace]
    have hpow (z : Circle) (i : ι) :
        (z : ℂ) ^ w i * (z : ℂ) ^ (m - w i) = (z : ℂ) ^ m := by
      rw [← zpow_add₀ (Circle.coe_ne_zero z), show w i + (m - w i) = m by omega]
    constructor
    · intro hx i
      rw [mem_circleWeightSpace]
      intro z
      apply smul_right_injective W (zpow_ne_zero (w i) (Circle.coe_ne_zero z))
      change (z : ℂ) ^ w i • β z (e x i) = (z : ℂ) ^ w i • ((z : ℂ) ^ (m - w i) • e x i)
      rw [smul_smul, hpow, ← hact, hx, map_smul]
      rfl
    · intro hx z
      apply e.injective
      funext i
      rw [hact, mem_circleWeightSpace.mp (hx i) z, smul_smul, hpow, map_smul]
      rfl
  refine
    { toFun := fun x i => ⟨e x.val i, (hmem x.val).mp x.prop i⟩
      invFun := fun x => ⟨e.symm (fun i => (x i).val), (hmem _).mpr fun i => ?_⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun x => funext fun i => Subtype.ext (congrFun (e.apply_symm_apply _) i)
      map_add' := fun x y => funext fun i => Subtype.ext (congrFun (map_add e x.val y.val) i)
      map_smul' := fun r x => funext fun i => Subtype.ext (congrFun (map_smul e r x.val) i) }
  rw [e.apply_symm_apply]
  exact (x i).prop

variable [Fintype ι] (b : Basis ι ℂ V) (w : ι → ℤ)
variable (hb : ∀ i, b i ∈ circleWeightSpace α (w i))

include hb

private theorem finrank_circleWeightSpace_eq_card (m : ℤ) :
    finrank ℂ (circleWeightSpace α m) = (Finset.univ.filter fun i => w i = m).card := by
  let s := Finset.univ.filter fun i => w i = m
  have hs : b '' {i | w i = m} = Set.range (fun i : s => b i) := by
    ext x
    simp [s]
  rw [circleWeightSpace_eq_span_basis b w hb, hs]
  have hlin : LinearIndependent ℂ (fun i : s => b i) :=
    b.linearIndependent.comp _ Subtype.val_injective
  rw [finrank_span_eq_card hlin, Fintype.card_coe]

/-- If the weights on the two factors are bounded above by `m` and `l`, respectively,
the tensor weight space at `m + l` has dimension the product of those at `m` and `l`. -/
theorem finrank_tensor_circleWeightSpace_top [FiniteDimensional ℂ W]
    {m l : ℤ} (hm : ∀ i, w i ≤ m) (hl : ∀ k > l, circleWeightSpace β k = ⊥) :
    finrank ℂ (circleWeightSpace (fun z => TensorProduct.map (α z) (β z)) (m + l)) =
      finrank ℂ (circleWeightSpace α m) * finrank ℂ (circleWeightSpace β l) := by
  rw [(tensorCircleWeightSpaceEquivPi b w hb (m + l)).finrank_eq, finrank_pi_fintype]
  have hterm (i : ι) : finrank ℂ (circleWeightSpace β (m + l - w i)) =
      if w i = m then finrank ℂ (circleWeightSpace β l) else 0 := by
    split_ifs with h
    · rw [h, show m + l - m = l by omega]
    · rw [hl _ (by have := hm i; omega), finrank_bot]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, finrank_circleWeightSpace_eq_card b w hb]
  simp

/-- A weight larger than the sum of two upper bounds vanishes in the tensor product. -/
theorem tensor_circleWeightSpace_eq_bot_of_lt {m l k : ℤ} (hm : ∀ i, w i ≤ m)
    (hl : ∀ j > l, circleWeightSpace β j = ⊥) (hk : m + l < k) :
    circleWeightSpace (fun z => TensorProduct.map (α z) (β z)) k = ⊥ := by
  let e := tensorCircleWeightSpaceEquivPi (β := β) b w hb k
  have h (i : ι) : Subsingleton (circleWeightSpace β (k - w i)) :=
    Submodule.subsingleton_iff_eq_bot.mpr (hl _ (by have := hm i; omega))
  apply Submodule.subsingleton_iff_eq_bot.mp
  exact ⟨fun x y => e.injective (funext fun i => (h i).elim _ _)⟩

end Langlands.Archimedean
