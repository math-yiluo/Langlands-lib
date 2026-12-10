import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Langlands.Representation.RealReductive.RegularCartanIncidence

/-! # The factors of the invariant integral at regular elements -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open scoped TensorProduct

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {α : 𝔥 →ₗ[ℝ] ℂ}

/-- On a Cartan root line, the adjoint action is multiplication by the root character. -/
theorem complexAdjoint_eq_rootCharacter_smul (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hα : R.IsCartanRoot 𝔥 α) (h : R.cartanSubgroup 𝔥)
    {X : R.complexLieAlgebra} (hX : X ∈ R.cartanRootSpace 𝔥 α) :
    R.complexAdjoint ((h : R.zeroGroup) : G) X = (R.cartanRootCharacter 𝔥 α h : ℂ) • X := by
  have hrank := R.finrank_cartanRootSpace_eq_one h𝔥 hα
  obtain ⟨c, hc, -⟩ :=
    LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hrank (R.cartanRootAction 𝔥 α h)
  have hdet : (R.cartanRootCharacter 𝔥 α h : ℂ) = c := by
    change LinearMap.det (R.cartanRootAction 𝔥 α h) = c
    simp [hc, hrank]
  rw [hdet]
  have he := LinearMap.congr_fun hc (⟨X, hX⟩ : R.cartanRootSpace 𝔥 α)
  exact congrArg Subtype.val he

/-- A root character cannot take the value one at a regular Cartan element. -/
theorem cartanRootCharacter_ne_one_of_regular (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) (hα : R.IsCartanRoot 𝔥 α) (h : R.cartanSubgroup 𝔥)
    (hreg : R.IsRegular ((h : R.zeroGroup) : G)) :
    (R.cartanRootCharacter 𝔥 α h : ℂ) ≠ 1 := by
  intro hχ
  obtain ⟨X, hX, hX0⟩ := (R.cartanRootSpace 𝔥 α).ne_bot_iff.mp hα.2
  have hfix := complexAdjoint_eq_rootCharacter_smul h𝔥 hα h hX
  rw [hχ, one_smul] at hfix
  obtain ⟨U, V, hUV⟩ := R.exists_eq_one_tmul_add_I_tmul X
  rw [hUV] at hfix
  have hU : R.adjoint ((h : R.zeroGroup) : G) U = U := by
    simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) hfix
  have hV : R.adjoint ((h : R.zeroGroup) : G) V = V := by
    simpa using congrArg (R.complexLieAlgebraCoefficient Complex.imLm) hfix
  have hfixed := R.eq_fixedSubalgebra_of_mem_cartanSubgroup hR hreg h𝔥.1 h.2
  have hU𝔥 : U ∈ 𝔥 := hfixed ▸ (R.mem_fixedSubalgebra.mpr hU)
  have hV𝔥 : V ∈ 𝔥 := hfixed ▸ (R.mem_fixedSubalgebra.mpr hV)
  apply hα.1
  ext Y
  have hbrU : ⁅(Y : R.lieAlgebra), U⁆ = 0 :=
    Subtype.ext (sub_eq_zero.mpr (R.commute_of_mem_cartan h𝔥.1 Y.2 hU𝔥).eq)
  have hbrV : ⁅(Y : R.lieAlgebra), V⁆ = 0 :=
    Subtype.ext (sub_eq_zero.mpr (R.commute_of_mem_cartan h𝔥.1 Y.2 hV𝔥).eq)
  have he := (mem_cartanRootSpace (R := R) (𝔥 := 𝔥)).mp hX Y
  let Yc : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)
  change ⁅Yc, X⁆ = α Y • X at he
  have hzero : ⁅Yc, X⁆ = 0 := by
    rw [hUV, lie_add Yc, LieAlgebra.ExtendScalars.bracket_tmul,
      LieAlgebra.ExtendScalars.bracket_tmul, hbrU, hbrV]
    simp
  exact (smul_eq_zero.mp (he.symm.trans hzero)).resolve_right hX0

private theorem exists_real_rootVector (hα : R.IsRealCartanRoot 𝔥 α) :
    ∃ U : R.lieAlgebra, U ≠ 0 ∧ (1 : ℂ) ⊗ₜ[ℝ] U ∈ R.cartanRootSpace 𝔥 α := by
  obtain ⟨X, hX, hX0⟩ := (R.cartanRootSpace 𝔥 α).ne_bot_iff.mp hα.1.2
  obtain ⟨U, V, hUV⟩ := R.exists_eq_one_tmul_add_I_tmul X
  have hpart (Y : 𝔥) :
      ⁅(Y : R.lieAlgebra), U⁆ = (α Y).re • U ∧
      ⁅(Y : R.lieAlgebra), V⁆ = (α Y).re • V := by
    have he := (mem_cartanRootSpace (R := R) (𝔥 := 𝔥)).mp hX Y
    let Yc : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)
    change ⁅Yc, X⁆ = α Y • X at he
    rw [hUV, lie_add Yc, LieAlgebra.ExtendScalars.bracket_tmul,
      LieAlgebra.ExtendScalars.bracket_tmul, one_mul, one_mul, smul_add,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul'] at he
    constructor
    · simpa [smul_eq_mul, Complex.mul_re, hα.2 Y] using
        congrArg (R.complexLieAlgebraCoefficient Complex.reLm) he
    · simpa [smul_eq_mul, Complex.mul_im, hα.2 Y] using
        congrArg (R.complexLieAlgebraCoefficient Complex.imLm) he
  have hroot (W : R.lieAlgebra) (hW : ∀ Y : 𝔥,
      ⁅(Y : R.lieAlgebra), W⁆ = (α Y).re • W) :
      (1 : ℂ) ⊗ₜ[ℝ] W ∈ R.cartanRootSpace 𝔥 α := by
    apply (R.mem_cartanRootSpace 𝔥).mpr
    intro Y
    have hreal : ((α Y).re : ℂ) = α Y :=
      Complex.ext (Complex.ofReal_re _) (by simp [hα.2 Y])
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, hW Y, ← TensorProduct.smul_tmul,
      Complex.real_smul, mul_one, hreal, TensorProduct.smul_tmul']
    simp
  by_cases hU : U = 0
  · refine ⟨V, fun hV => hX0 (by simp [hUV, hU, hV]), hroot V fun Y => (hpart Y).2⟩
  · exact ⟨U, hU, hroot U fun Y => (hpart Y).1⟩

/-- A real root has a real-valued character on the Cartan subgroup. -/
theorem cartanRootCharacter_im_eq_zero_of_real (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hα : R.IsRealCartanRoot 𝔥 α) (h : R.cartanSubgroup 𝔥) :
    (R.cartanRootCharacter 𝔥 α h : ℂ).im = 0 := by
  obtain ⟨U, hU, hroot⟩ := exists_real_rootVector hα
  have he := complexAdjoint_eq_rootCharacter_smul h𝔥 hα.1 h hroot
  rw [R.complexAdjoint_tmul, TensorProduct.smul_tmul'] at he
  have hi : (R.cartanRootCharacter 𝔥 α h : ℂ).im • U = 0 := by
    simpa [smul_eq_mul] using
      (congrArg (R.complexLieAlgebraCoefficient Complex.imLm) he).symm
  exact (smul_eq_zero.mp hi).resolve_right hU

private theorem rootFactor_ne_zero (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) (hα : R.IsCartanRoot 𝔥 α) (h : R.cartanSubgroup 𝔥)
    (hreg : R.IsRegular ((h : R.zeroGroup) : G)) :
    1 - ((R.cartanRootCharacter 𝔥 α h)⁻¹ : ℂˣ).val ≠ 0 := by
  rw [sub_ne_zero, Units.val_inv_eq_inv_val]
  intro he
  exact cartanRootCharacter_ne_one_of_regular hR h𝔥 hα h hreg (inv_eq_one.mp he.symm)

/-- The Weyl denominator is nonzero on the ρ-cover of the regular set. -/
theorem weylDenominator_ne_zero_of_isRegular (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) {P : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) (x : R.rhoCover 𝔥 P)
    (hreg : R.IsRegular (((x.val.1 : R.cartanSubgroup 𝔥) : R.zeroGroup) : G)) :
    R.weylDenominator 𝔥 P x ≠ 0 :=
  mul_ne_zero (Units.ne_zero x.val.2) (Finset.prod_ne_zero_iff.mpr fun α hα =>
    rootFactor_ne_zero hR h𝔥 ((hP.1 α).mpr (Or.inl hα)) x.val.1 hreg)

/-- The real-root sign is nonzero at a regular Cartan element. -/
theorem realRootSign_ne_zero_of_isRegular (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) (P : Finset (𝔥 →ₗ[ℝ] ℂ)) (h : R.cartanSubgroup 𝔥)
    (hreg : R.IsRegular ((h : R.zeroGroup) : G)) :
    R.realRootSign 𝔥 P h ≠ 0 := by
  classical
  let s := P.filter (R.IsRealCartanRoot 𝔥)
  let d (α : 𝔥 →ₗ[ℝ] ℂ) : ℂ := 1 - ((R.cartanRootCharacter 𝔥 α h)⁻¹ : ℂˣ).val
  have hreal (α : 𝔥 →ₗ[ℝ] ℂ) (hα : α ∈ s) : (↑(d α).re : ℂ) = d α := by
    have hi := cartanRootCharacter_im_eq_zero_of_real h𝔥 (Finset.mem_filter.mp hα).2 h
    exact Complex.ext (Complex.ofReal_re _) (by
      simp [d, Units.val_inv_eq_inv_val, Complex.inv_im, hi])
  have hprod : (↑(∏ α ∈ s, (d α).re) : ℂ) = ∏ α ∈ s, d α := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl hreal
  have hn : (∏ α ∈ s, d α).re ≠ 0 := by
    intro he
    have h0 := congrArg Complex.re hprod
    rw [Complex.ofReal_re, he] at h0
    have hd : (∏ α ∈ s, d α) = 0 := hprod.symm.trans (by simp [h0])
    exact (Finset.prod_ne_zero_iff.mpr fun α hα =>
      rootFactor_ne_zero hR h𝔥 (Finset.mem_filter.mp hα).2.1 h hreg) hd
  change ((SignType.sign (∏ α ∈ s, d α).re : SignType) : ℝ) ≠ 0
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · simp [sign_neg hneg]
  · simp [sign_pos hpos]

end Langlands.RealReductive.RealReductiveGroup
