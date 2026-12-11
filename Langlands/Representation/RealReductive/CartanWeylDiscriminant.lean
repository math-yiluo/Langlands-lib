import Langlands.Representation.RealReductive.CartanRegularFactors
import Langlands.Representation.RealReductive.CartanRootSpaceDimension
import Langlands.Representation.RealReductive.RhoCoverWeylTranslate
import Langlands.Representation.RealReductive.WeylDiscriminantRank
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! # The Weyl discriminant and the norm of the Cartan denominator -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Classical Function _root_.Polynomial

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)}

private def signedCartanWeight (P : Finset (𝔥 →ₗ[ℝ] ℂ)) : Option (P ⊕ P) → (𝔥 →ₗ[ℝ] ℂ)
  | none => 0
  | some (Sum.inl α) => α
  | some (Sum.inr α) => -α.val

private theorem signedCartanWeight_injective (hP : R.IsCartanPositiveSystem 𝔥 P) :
    Injective (signedCartanWeight P) := by
  have hNZ (α : P) : α.val ≠ 0 := (hP.isCartanRoot α.2).1
  have hOpp (α β : P) : α.val ≠ -β.val := by
    intro he
    exact hP.2.1 β β.2 (he ▸ α.2)
  intro i j hij
  rcases i with _ | (α | α) <;> rcases j with _ | (β | β)
  all_goals
    simp only [signedCartanWeight] at hij
    first
    | rfl
    | exact (hNZ _ hij).elim
    | exact (hNZ _ hij.symm).elim
    | exact (hNZ _ (neg_eq_zero.mp hij)).elim
    | exact (hNZ _ (neg_eq_zero.mp hij.symm)).elim
    | exact (hOpp _ _ hij).elim
    | exact (hOpp _ _ hij.symm).elim
    | simp only [Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq]
      apply Subtype.ext
      simpa using hij

private theorem isInternal_signedCartanWeight (h𝔥 : R.IsCartanSubalgebra 𝔥)
    (hP : R.IsCartanPositiveSystem 𝔥 P) :
    DirectSum.IsInternal (fun i => R.cartanRootSpace 𝔥 (signedCartanWeight P i)) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((R.iSupIndep_cartanRootSpace h𝔥).comp (signedCartanWeight_injective hP)) ?_
  rw [← R.iSup_cartanRootSpace_eq_top h𝔥]
  refine le_antisymm (iSup_le fun i => le_iSup (R.cartanRootSpace 𝔥) (signedCartanWeight P i))
    (iSup_le fun α => ?_)
  by_cases hα : α = 0
  · subst α
    exact le_iSup (fun i => R.cartanRootSpace 𝔥 (signedCartanWeight P i)) none
  by_cases hS : R.cartanRootSpace 𝔥 α = ⊥
  · rw [hS]
    exact bot_le
  rcases (hP.1 α).mp ⟨hα, hS⟩ with hp | hn
  · exact le_iSup (fun i => R.cartanRootSpace 𝔥 (signedCartanWeight P i)) (some (Sum.inl ⟨α, hp⟩))
  · simpa only [signedCartanWeight, neg_neg] using
      le_iSup (fun i => R.cartanRootSpace 𝔥 (signedCartanWeight P i)) (some (Sum.inr ⟨-α, hn⟩))

private theorem charpoly_adjointDifference_of_mem_cartan (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hP : R.IsCartanPositiveSystem 𝔥 P) (h : R.cartanSubgroup 𝔥) :
    ((R.adjointDifference ((h : R.zeroGroup) : G)).charpoly.map (algebraMap ℝ ℂ)) =
      X ^ Module.finrank ℝ 𝔥 *
        ∏ α ∈ P, (X - C ((R.cartanRootCharacter 𝔥 α h : ℂ) - 1)) *
          (X - C ((R.cartanRootCharacter 𝔥 (-α) h : ℂ) - 1)) := by
  classical
  let g : G := (h : R.zeroGroup)
  let T := (R.adjointDifference g).baseChange ℂ
  have hT : T = (R.complexAdjoint g).toLinearMap - LinearMap.id := by
    dsimp only [T, adjointDifference]
    rw [LinearMap.baseChange_sub]
    change (R.adjoint g).toLinearMap.baseChange ℂ - (LinearMap.id : Module.End ℝ R.lieAlgebra).baseChange ℂ = _
    rw [LinearMap.baseChange_id]
    rfl
  let d : Option (P ⊕ P) → ℂ
    | none => 0
    | some (Sum.inl α) => (R.cartanRootCharacter 𝔥 α h : ℂ) - 1
    | some (Sum.inr α) => (R.cartanRootCharacter 𝔥 (-α.val) h : ℂ) - 1
  let S (i : Option (P ⊕ P)) := R.cartanRootSpace 𝔥 (signedCartanWeight P i)
  let b := (isInternal_signedCartanWeight h𝔥.1 hP).collectedBasis fun i => Module.finBasis ℂ (S i)
  have hEigen (i : Option (P ⊕ P)) (Z : R.complexLieAlgebra) (hZ : Z ∈ S i) :
      T Z = d i • Z := by
    rw [hT]
    change R.complexAdjoint g Z - Z = _
    rcases i with _ | (α | α)
    · rw [complexAdjoint_eq_self_of_mem_zeroRootSpace h𝔥.1 h hZ, sub_self]
      simp [d]
    · rw [complexAdjoint_eq_rootCharacter_smul h𝔥 (hP.isCartanRoot α.2) h hZ]
      simp [d, sub_smul]
    · have hα : R.IsCartanRoot 𝔥 (-α.val) := (hP.1 _).mpr (Or.inr (by simp))
      rw [complexAdjoint_eq_rootCharacter_smul h𝔥 hα h hZ]
      simp [d, sub_smul]
  have hb (j : Σ i, Fin (Module.finrank ℂ (S i))) : b j ∈ S j.1 :=
    DirectSum.IsInternal.collectedBasis_mem _ _ j
  have hMat : LinearMap.toMatrix b b T = Matrix.diagonal (fun j => d j.1) := by
    ext i j
    rw [LinearMap.toMatrix_apply, hEigen j.1 (b j) (hb j), map_smul, b.repr_self]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  rw [← LinearMap.charpoly_baseChange]
  change T.charpoly = _
  rw [← T.charpoly_toMatrix b, hMat, Matrix.charpoly_diagonal,
    Fintype.prod_sigma, Fintype.prod_option, Fintype.prod_sum_type]
  have hDim (α : P) : Module.finrank ℂ (S (some (Sum.inl α))) = 1 :=
    R.finrank_cartanRootSpace_eq_one h𝔥 (hP.isCartanRoot α.2)
  have hDimNeg (α : P) : Module.finrank ℂ (S (some (Sum.inr α))) = 1 :=
    R.finrank_cartanRootSpace_eq_one h𝔥 ((hP.1 (-α.val)).mpr (Or.inr (by simp)))
  have hDimZero : Module.finrank ℂ (S none) = Module.finrank ℝ 𝔥 := finrank_cartanRootSpace_zero h𝔥.1
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hDim, hDimNeg, hDimZero, d,
    map_zero, sub_zero, pow_one]
  rw [← Finset.prod_mul_distrib]
  exact congrArg (fun q : ℂ[X] => X ^ Module.finrank ℝ 𝔥 * q) (Finset.prod_coe_sort P
    (fun α => (X - C ((R.cartanRootCharacter 𝔥 α h : ℂ) - 1)) *
      (X - C ((R.cartanRootCharacter 𝔥 (-α) h : ℂ) - 1))))

/-- In the complex adjoint representation the discriminant is the product over
the pairs of opposite roots. -/
theorem weylDiscriminant_eq_rootProduct
    (h𝔥 : R.IsThetaStableCartan 𝔥) (hP : R.IsCartanPositiveSystem 𝔥 P) (h : R.cartanSubgroup 𝔥) :
    (R.weylDiscriminant ((h : R.zeroGroup) : G) : ℂ) =
      ∏ α ∈ P, (1 - (R.cartanRootCharacter 𝔥 α h : ℂ)) *
        (1 - ((R.cartanRootCharacter 𝔥 α h : ℂ)⁻¹)) := by
  let p : ℂ[X] := ∏ α ∈ P, (X - C ((R.cartanRootCharacter 𝔥 α h : ℂ) - 1)) *
    (X - C ((R.cartanRootCharacter 𝔥 (-α) h : ℂ) - 1))
  have hp :
      ((R.adjointDifference ((h : R.zeroGroup) : G)).charpoly.map (algebraMap ℝ ℂ)).coeff
        (Module.finrank ℝ 𝔥) = (X ^ Module.finrank ℝ 𝔥 * p).coeff (Module.finrank ℝ 𝔥) :=
    congrArg (fun q : ℂ[X] => q.coeff (Module.finrank ℝ 𝔥))
      (charpoly_adjointDifference_of_mem_cartan h𝔥 hP h)
  rw [coeff_map] at hp
  rw [R.weylDiscriminant_eq_coeff_adjointDifference_at_rank, ← R.finrank_cartan_eq_rank h𝔥.1]
  have hCoeff : (X ^ Module.finrank ℝ 𝔥 * p).coeff (Module.finrank ℝ 𝔥) = p.coeff 0 := by
    simpa only [zero_add] using coeff_X_pow_mul p (Module.finrank ℝ 𝔥) 0
  refine hp.trans (hCoeff.trans ?_)
  simp only [p, coeff_zero_prod, mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, neg_sub,
    cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan h𝔥), Units.val_inv_eq_inv_val]

/-- The norm of the full Weyl denominator equals the square root of the
absolute discriminant on the Cartan subgroup. -/
theorem norm_weylDenominator_eq_sqrt_abs_discriminant
    (h𝔥 : R.IsThetaStableCartan 𝔥) (hP : R.IsCartanPositiveSystem 𝔥 P)
    (x : R.rhoCover 𝔥 P) :
    ‖R.weylDenominator 𝔥 P x‖ =
      Real.sqrt |R.weylDiscriminant (((x.val.1 : R.cartanSubgroup 𝔥) : R.zeroGroup) : G)| := by
  have hz : ‖(x.val.2 : ℂ)‖ ^ 2 = ∏ α ∈ P, ‖(R.cartanRootCharacter 𝔥 α x.val.1 : ℂ)‖ := by
    have he := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) ((R.mem_rhoCover 𝔥).mp x.2)
    change ‖((x.val.2 ^ 2 : ℂˣ) : ℂ)‖ = ‖(Units.coeHom ℂ) (R.rhoSquareCharacter 𝔥 P x.val.1)‖ at he
    rw [rhoSquareCharacter_apply, map_prod] at he
    simpa only [Units.val_pow_eq_pow_val, norm_pow, norm_prod, Units.coeHom_apply] using he
  rw [← Real.sqrt_sq (norm_nonneg (R.weylDenominator 𝔥 P x))]
  apply congrArg Real.sqrt
  rw [← Real.norm_eq_abs, ← Complex.norm_real, weylDiscriminant_eq_rootProduct h𝔥 hP,
    norm_prod, weylDenominator, norm_mul, norm_prod, mul_pow, hz, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  simp only [Units.val_inv_eq_inv_val]
  refine Finset.prod_congr rfl fun α _ => ?_
  let z : ℂˣ := R.cartanRootCharacter 𝔥 α x.val.1
  have he : ‖1 - (z : ℂ)‖ = ‖(z : ℂ)‖ * ‖1 - (z : ℂ)⁻¹‖ := by
    rw [← norm_mul, mul_sub, mul_one, mul_inv_cancel₀ z.ne_zero, norm_sub_rev]
  rw [norm_mul, he, pow_two, mul_assoc]

end Langlands.RealReductive.RealReductiveGroup
