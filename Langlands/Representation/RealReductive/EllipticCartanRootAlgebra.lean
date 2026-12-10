import Langlands.Representation.RealReductive.CartanCorootZeroLieAlgebra
import Langlands.Representation.RealReductive.CompactCartanRhoDominance
import Langlands.Representation.RealReductive.EllipticCartanRoots
import Langlands.Representation.RealReductive.CartanRootAction

/-! # Brackets and characters of elliptic Cartan roots -/

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) {h : LieSubalgebra ℝ R.lieAlgebra}

private theorem complex_smul_lie (z : ℂ) (X Y : R.complexLieAlgebra) :
    ⁅z • X, Y⁆ = z • ⁅X, Y⁆ :=
  smul_lie (R := ℂ) z X Y

private theorem complex_lie_smul (z : ℂ) (X Y : R.complexLieAlgebra) :
    ⁅X, z • Y⁆ = z • ⁅X, Y⁆ :=
  lie_smul (R := ℂ) z X Y

/-- The complex coroot with the normalization from an `sl₂` triple. -/
noncomputable def normalizedCartanCoroot (α : h →ₗ[ℝ] ℂ) : R.complexLieAlgebra :=
  (2 / α (R.corootVector h α)) • ((1 : ℂ) ⊗ₜ[ℝ] (R.corootVector h α : R.lieAlgebra))

private theorem lie_normalizedCartanCoroot {α β : h →ₗ[ℝ] ℂ} {Y : R.complexLieAlgebra}
    (hY : Y ∈ R.cartanRootSpace h β) :
    ⁅R.normalizedCartanCoroot α, Y⁆ =
      (2 / α (R.corootVector h α) * β (R.corootVector h α)) • Y := by
  rw [normalizedCartanCoroot, R.complex_smul_lie,
    (R.mem_cartanRootSpace h).mp hY (R.corootVector h α), smul_smul]

/-- The imaginary trace dual of any root of an elliptic Cartan has positive squared length. -/
theorem rootPairing_self_pos_of_isEllipticCartan (hI : R.IsInnerType) (hh : R.IsEllipticCartan h)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot h α) :
    0 < R.rootPairing h α α := by
  let H := R.corootVector h α
  have hDual := R.isCorootVector_corootVector h
    (R.exists_corootVector_of_isCartanSubalgebra h hh.1.1 α)
  have hH : (H : R.lieAlgebra) ≠ 0 := by
    intro h0
    apply hα.1
    refine LinearMap.ext fun Y => Complex.ext ?_ ?_
    · simpa using (R.isImaginaryCartanRoot_of_isEllipticCartan hh hα).2 Y
    · have hY := hDual Y
      change -traceForm ((H : R.lieAlgebra) : A) ((Y : R.lieAlgebra) : A) = (α Y).im at hY
      rw [h0, ZeroMemClass.coe_zero, traceForm_zero_left, neg_zero] at hY
      simpa using hY.symm
  change 0 < (α H).im
  rw [← hDual H]
  exact R.neg_traceForm_self_pos
    (R.mem_realKAlgebra_of_mem_lieZeroGroup hI hh H.property
      (R.corootVector_mem_lieZeroGroup hh.1.1 hα)) hH

private theorem exists_isSl2Triple_ellipticCartan (hI : R.IsInnerType) (hh : R.IsEllipticCartan h)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot h α) :
    ∃ E ∈ R.cartanRootSpace h α, ∃ F ∈ R.cartanRootSpace h (-α),
      IsSl2Triple (R.normalizedCartanCoroot α) E F := by
  let H := R.corootVector h α
  let Hc : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (H : R.lieAlgebra)
  let c : ℂ := 2 / α H
  have hPos : 0 < (α H).im := R.rootPairing_self_pos_of_isEllipticCartan hI hh hα
  have hαH : α H ≠ 0 := fun h0 => by simp [h0] at hPos
  have hHc : Hc ≠ 0 := by
    intro h0
    apply hαH
    have h := congrArg (R.complexLieAlgebraCoefficient Complex.reLm) h0
    rw [show Hc = (1 : ℂ) ⊗ₜ[ℝ] (H : R.lieAlgebra) from rfl,
      complexLieAlgebraCoefficient_tmul, map_zero] at h
    change (1 : ℂ).re • (H : R.lieAlgebra) = 0 at h
    rw [Complex.one_re, one_smul] at h
    rw [show H = 0 from Subtype.ext h, map_zero]
  have hc : c ≠ 0 := div_ne_zero (by norm_num) hαH
  have hcα : c * α H = 2 := div_mul_cancel₀ _ hαH
  obtain ⟨E, hE, F, hF, hEF⟩ :=
    R.exists_bracket_eq_corootVector_of_isImaginaryCartanRoot hh.1
      (R.isImaginaryCartanRoot_of_isEllipticCartan hh hα)
  refine ⟨E, hE, c • F, (R.cartanRootSpace h (-α)).smul_mem _ hF,
    smul_ne_zero hc hHc, ?_, ?_, ?_⟩
  · rw [R.complex_lie_smul, hEF, normalizedCartanCoroot]
  · rw [R.lie_normalizedCartanCoroot hE, hcα, two_smul, two_nsmul]
  · rw [R.lie_normalizedCartanCoroot ((R.cartanRootSpace h (-α)).smul_mem c hF),
      LinearMap.neg_apply, mul_neg, hcα, neg_smul, two_smul, two_nsmul]

private theorem cartanRootCharacter_add_of_lie_ne_zero (hh : R.IsThetaStableCartan h)
    {α β : h →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot h α) (hβ : R.IsCartanRoot h β)
    (hαβ : R.IsCartanRoot h (α + β)) (b : R.cartanSubgroup h)
    {E F : R.complexLieAlgebra} (hE : E ∈ R.cartanRootSpace h α)
    (hF : F ∈ R.cartanRootSpace h β) (hEF : ⁅E, F⁆ ≠ 0) :
    R.cartanRootCharacter h (α + β) b =
      R.cartanRootCharacter h α b * R.cartanRootCharacter h β b := by
  have h := (R.complexAdjoint ((b : R.zeroGroup) : G)).map_lie E F
  rw [R.complexAdjoint_eq_cartanRootCharacter_smul hh hαβ (g := b)
    (R.lie_mem_cartanRootSpace_add hE hF),
    R.complexAdjoint_eq_cartanRootCharacter_smul hh hα b hE,
    R.complexAdjoint_eq_cartanRootCharacter_smul hh hβ b hF,
    R.complex_smul_lie, R.complex_lie_smul, smul_smul] at h
  apply Units.ext
  exact (smul_left_injective ℂ hEF) h

/-- If the sum of two elliptic Cartan roots is a root, its character is the product. -/
theorem cartanRootCharacter_add_of_isEllipticCartan (hI : R.IsInnerType) (hh : R.IsEllipticCartan h)
    {α β : h →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot h α) (hβ : R.IsCartanRoot h β)
    (hαβ : R.IsCartanRoot h (α + β)) (b : R.cartanSubgroup h) :
    R.cartanRootCharacter h (α + β) b =
      R.cartanRootCharacter h α b * R.cartanRootCharacter h β b := by
  obtain ⟨E, hE, F, hF, ht⟩ := R.exists_isSl2Triple_ellipticCartan hI hh hα
  obtain ⟨Y, hY, hY0⟩ := (R.cartanRootSpace h β).ne_bot_iff.mp hβ.2
  obtain ⟨Z, hZ, hZ0⟩ := (R.cartanRootSpace h (α + β)).ne_bot_iff.mp hαβ.2
  by_cases hEY : ⁅E, Y⁆ = 0
  · let H := R.corootVector h α
    let c : ℂ := 2 / α H
    let m : ℂ := c * β H
    have hαH : α H ≠ 0 := fun he => by
      have h := R.rootPairing_self_pos_of_isEllipticCartan hI hh hα
      change 0 < (α H).im at h
      simp [he] at h
    have hZweight : ⁅R.normalizedCartanCoroot α, Z⁆ = (m + 2) • Z := by
      rw [R.lie_normalizedCartanCoroot hZ, LinearMap.add_apply,
        mul_add, show c * α H = 2 from div_mul_cancel₀ _ hαH, add_comm 2 m]
    have hFZ : ⁅F, Z⁆ ≠ 0 := by
      intro hz
      have hp : ht.HasPrimitiveVectorWith Y m := ⟨hY0, R.lie_normalizedCartanCoroot hY, hEY⟩
      have hp' : ht.symm.HasPrimitiveVectorWith Z (-(m + 2)) := by
        refine ⟨hZ0, ?_, hz⟩
        rw [neg_lie, hZweight, neg_smul]
      obtain ⟨n, hn⟩ := hp.exists_nat
      obtain ⟨k, hk⟩ := hp'.exists_nat
      have hn' := congrArg Complex.re hn
      have hk' := congrArg Complex.re hk
      norm_num [Complex.add_re, Complex.neg_re] at hn' hk'
      linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
    have hNeg : R.IsCartanRoot h (-α) :=
      ⟨neg_ne_zero.mpr hα.1, (R.cartanRootSpace h (-α)).ne_bot_iff.mpr ⟨F, hF, ht.f_ne_zero⟩⟩
    have hSum : -α + (α + β) = β := neg_add_cancel_left α β
    have hMul := R.cartanRootCharacter_add_of_lie_ne_zero hh.1 hNeg hαβ (hSum.symm ▸ hβ)
      b hF hZ hFZ
    rw [hSum, cartanRootCharacter_neg (R.daggerLie_mem_of_isThetaStableCartan hh.1)] at hMul
    exact eq_mul_of_inv_mul_eq hMul.symm
  · exact R.cartanRootCharacter_add_of_lie_ne_zero hh.1 hα hβ hαβ b hE hY hEY

/-- A positive coroot pairing forces the difference of distinct roots to be a root. -/
theorem isCartanRoot_sub_of_rootPairing_pos_of_isEllipticCartan
    (hI : R.IsInnerType) (hh : R.IsEllipticCartan h) {α β : h →ₗ[ℝ] ℂ}
    (hα : R.IsCartanRoot h α) (hβ : R.IsCartanRoot h β) (hne : β ≠ α)
    (hPos : 0 < R.rootPairing h β α) :
    R.IsCartanRoot h (β - α) := by
  obtain ⟨E, _, F, hF, ht⟩ := R.exists_isSl2Triple_ellipticCartan hI hh hα
  obtain ⟨Y, hY, hY0⟩ := (R.cartanRootSpace h β).ne_bot_iff.mp hβ.2
  let H := R.corootVector h α
  let c : ℂ := 2 / α H
  have hαHim : 0 < (α H).im := R.rootPairing_self_pos_of_isEllipticCartan hI hh hα
  have hβHim : 0 < (β H).im := hPos
  have hpos : 0 < (c * β H).re := by
    have hαHre := (R.isImaginaryCartanRoot_of_isEllipticCartan hh hα).2 H
    have hβHre := (R.isImaginaryCartanRoot_of_isEllipticCartan hh hβ).2 H
    have asImaginary (z : ℂ) (hz : z.re = 0) : z = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hz]
    change 0 < ((2 / α H) * β H).re
    rw [div_mul_eq_mul_div, asImaginary (β H) hβHre, asImaginary (α H) hαHre,
      ← mul_assoc, mul_div_mul_right _ _ Complex.I_ne_zero, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
    exact div_pos (mul_pos (by norm_num) hβHim) hαHim
  have hFY : ⁅F, Y⁆ ≠ 0 := by
    intro hz
    have hp : ht.symm.HasPrimitiveVectorWith Y (-(c * β H)) := by
      refine ⟨hY0, ?_, hz⟩
      rw [neg_lie, R.lie_normalizedCartanCoroot hY, neg_smul]
    obtain ⟨n, hn⟩ := hp.exists_nat
    have hn' := congrArg Complex.re hn
    simp only [Complex.neg_re, Complex.natCast_re] at hn'
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨sub_ne_zero.mpr hne, (R.cartanRootSpace h (β - α)).ne_bot_iff.mpr ⟨_, ?_, hFY⟩⟩
  simpa only [sub_eq_add_neg, add_comm] using R.lie_mem_cartanRootSpace_add hF hY

end Langlands.RealReductive.RealReductiveGroup
