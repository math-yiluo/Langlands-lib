import Langlands.Representation.RealReductive.CartanRegularFactors
import Langlands.Representation.RealReductive.EllipticRhoCover
import Langlands.Representation.RealReductive.RhoCoverProduct

/-! # Transfer of genuine characters to the imaginary-root cover -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Classical

private def unitPhase : ℂˣ →* ℂˣ where
  toFun z := Units.mk0 ((z : ℂ) / (‖(z : ℂ)‖ : ℂ))
    (div_ne_zero (Units.ne_zero z) (by exact_mod_cast norm_ne_zero_iff.mpr (Units.ne_zero z)))
  map_one' := Units.ext (by simp)
  map_mul' z z' := Units.ext (by
    simp only [Units.val_mk0, Units.val_mul, norm_mul, Complex.ofReal_mul, mul_div_mul_comm])

private theorem continuous_unitPhase : Continuous unitPhase := by
  apply Units.isEmbedding_val₀.isInducing.continuous_iff.mpr
  change Continuous (fun z : ℂˣ => (z : ℂ) / (‖(z : ℂ)‖ : ℂ))
  exact Units.continuous_val.div
    (Complex.continuous_ofReal.comp Units.continuous_val.norm)
    (fun z => by exact_mod_cast norm_ne_zero_iff.mpr (Units.ne_zero z))

private theorem unitPhase_eq_sign {z : ℂˣ} (hz : (z : ℂ).im = 0) :
    (unitPhase z : ℂ) = (((SignType.sign (z : ℂ).re : SignType) : ℝ) : ℂ) := by
  have hr : (((z : ℂ).re : ℝ) : ℂ) = (z : ℂ) :=
    Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans hz.symm)
  have hz0 : (z : ℂ).re ≠ 0 := fun h =>
    Units.ne_zero z (hr.symm.trans (by simp [h]))
  change (z : ℂ) / (‖(z : ℂ)‖ : ℂ) = _
  rw [← hr, Complex.norm_real]
  obtain hneg | hpos := lt_or_gt_of_ne hz0
  · simp [sign_neg hneg, abs_of_neg hneg, hz0]
  · simp [sign_pos hpos, abs_of_pos hpos, hz0]

private theorem norm_unitPhase (z : ℂˣ) : ‖(unitPhase z : ℂ)‖ = 1 := by
  change ‖(z : ℂ) / (‖(z : ℂ)‖ : ℂ)‖ = 1
  rw [norm_div, Complex.norm_real, norm_norm,
    div_self (norm_ne_zero_iff.mpr (Units.ne_zero z))]

private def sqrtNorm : ℂˣ →* ℂˣ where
  toFun z := Units.mk0 (Real.sqrt ‖(z : ℂ)‖ : ℂ)
    (by exact_mod_cast Real.sqrt_ne_zero'.mpr (norm_pos_iff.mpr (Units.ne_zero z)))
  map_one' := Units.ext (by simp)
  map_mul' z z' := Units.ext (by
    simp only [Units.val_mk0, Units.val_mul, norm_mul, Real.sqrt_mul (norm_nonneg _),
      Complex.ofReal_mul])

private theorem coe_sqrtNorm (z : ℂˣ) : (sqrtNorm z : ℂ) = (Real.sqrt ‖(z : ℂ)‖ : ℂ) :=
  rfl

private theorem continuous_sqrtNorm : Continuous sqrtNorm := by
  apply Units.isEmbedding_val₀.isInducing.continuous_iff.mpr
  change Continuous (fun z : ℂˣ => (Real.sqrt ‖(z : ℂ)‖ : ℂ))
  exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp Units.continuous_val.norm)

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {Φ Φ₀ ΦI : Finset (𝔥 →ₗ[ℝ] ℂ)}

/-- For two lifts of the same Cartan element, the ratio of the norms of the second
coordinates is the positive square root of the norm of the complementary root character. -/
theorem norm_rhoCoverSecond_eq_of_subset (hsub : ΦI ⊆ Φ₀) (x₀ : R.rhoCover 𝔥 Φ₀)
    (xI : R.rhoCover 𝔥 ΦI) (hh : x₀.val.1 = xI.val.1) :
    ‖(x₀.val.2 : ℂ)‖ = ‖(xI.val.2 : ℂ)‖ *
      Real.sqrt ‖(R.rhoSquareCharacter 𝔥 (Φ₀ \ ΦI) xI.val.1 : ℂ)‖ := by
  have hprod : R.rhoSquareCharacter 𝔥 Φ₀ xI.val.1 =
      R.rhoSquareCharacter 𝔥 (Φ₀ \ ΦI) xI.val.1 * R.rhoSquareCharacter 𝔥 ΦI xI.val.1 := by
    simp only [rhoSquareCharacter_apply]
    exact (Finset.prod_sdiff hsub).symm
  have hsq : x₀.val.2 ^ 2 =
      (xI.val.2 ^ 2) * R.rhoSquareCharacter 𝔥 (Φ₀ \ ΦI) xI.val.1 := by
    rw [(R.mem_rhoCover 𝔥).mp x₀.2, hh, hprod, (R.mem_rhoCover 𝔥).mp xI.2, mul_comm]
  have hn := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) hsq
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, norm_mul, norm_pow] at hn
  have hs := congrArg Real.sqrt hn
  simpa only [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    using hs

private def realRootSignChangeCharacter (Φ₀ Φ : Finset (𝔥 →ₗ[ℝ] ℂ)) :
    R.cartanSubgroup 𝔥 →* ℂˣ :=
  ∏ α ∈ (Φ \ Φ₀).filter (R.IsRealCartanRoot 𝔥), unitPhase.comp (R.cartanRootCharacter 𝔥 α)

private theorem continuous_realRootSignChangeCharacter :
    Continuous (realRootSignChangeCharacter (R := R) Φ₀ Φ) := by
  change Continuous fun h => realRootSignChangeCharacter (R := R) Φ₀ Φ h
  simp only [realRootSignChangeCharacter, MonoidHom.finsetProd_apply, MonoidHom.comp_apply]
  exact continuous_finsetProd _ fun α _ => continuous_unitPhase.comp
    (R.continuous_cartanRootCharacter 𝔥 α)

private theorem realRootSignChangeCharacter_apply (h𝔥 : R.IsThetaStableCartan 𝔥)
    (h : R.cartanSubgroup 𝔥) :
    (realRootSignChangeCharacter (R := R) Φ₀ Φ h : ℂ) =
      ∏ α ∈ (Φ \ Φ₀).filter (R.IsRealCartanRoot 𝔥),
        (((SignType.sign (R.cartanRootCharacter 𝔥 α h : ℂ).re : SignType) : ℝ) : ℂ) := by
  simp only [realRootSignChangeCharacter, MonoidHom.finsetProd_apply, MonoidHom.comp_apply,
    Units.coe_prod]
  exact Finset.prod_congr rfl fun α hα =>
    unitPhase_eq_sign (cartanRootCharacter_im_eq_zero_of_real h𝔥 (Finset.mem_filter.mp hα).2 h)

private theorem norm_realRootSignChangeCharacter (h : R.cartanSubgroup 𝔥) :
    ‖(realRootSignChangeCharacter (R := R) Φ₀ Φ h : ℂ)‖ = 1 := by
  simp [realRootSignChangeCharacter, MonoidHom.finsetProd_apply, Units.coe_prod, norm_prod,
    norm_unitPhase]

/-- A unitary genuine character transfers to a unitary genuine character on the
imaginary-root cover. The same construction applies to any subset of the second system. -/
theorem exists_isImaginaryCoverTransfer (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hΦ : R.IsCartanPositiveSystem 𝔥 Φ) (hΦ₀ : R.IsCartanPositiveSystem 𝔥 Φ₀)
    (hsub : ΦI ⊆ Φ₀) {η : R.rhoCover 𝔥 Φ →* ℂˣ}
    (hη : R.IsGenuineRhoCoverCharacter 𝔥 Φ η) (hUnit : ∀ x, ‖(η x : ℂ)‖ = 1) :
    ∃ ηI : R.rhoCover 𝔥 ΦI →* ℂˣ, R.IsGenuineRhoCoverCharacter 𝔥 ΦI ηI ∧
      (∀ x, ‖(ηI x : ℂ)‖ = 1) ∧ R.IsImaginaryCoverTransfer 𝔥 Φ Φ₀ ΦI η ηI := by
  let ψ := rhoCoverCharacterToBase hη * R.rhoShiftCharacter 𝔥 Φ₀ Φ *
    sqrtNorm.comp (R.rhoSquareCharacter 𝔥 (Φ₀ \ ΦI)) * realRootSignChangeCharacter Φ₀ Φ
  let ηI : R.rhoCover 𝔥 ΦI →* ℂˣ :=
    (MonoidHom.snd _ _).comp (R.rhoCover 𝔥 ΦI).subtype *
      ψ.comp (R.rhoCoverProjection 𝔥 ΦI)
  have hψ : Continuous ψ :=
    (((continuous_rhoCoverCharacterToBase hη (continuous_rhoSquareCharacter Φ).continuousAt).mul
      (continuous_rhoShiftCharacter Φ₀ Φ)).mul
      (continuous_sqrtNorm.comp (continuous_rhoSquareCharacter (Φ₀ \ ΦI)))).mul
      continuous_realRootSignChangeCharacter
  have hGenuine : R.IsGenuineRhoCoverCharacter 𝔥 ΦI ηI := by
    refine ⟨(continuous_snd.comp continuous_subtype_val).mul
      (hψ.comp (continuous_fst.comp continuous_subtype_val)), ?_⟩
    intro x y h₁ h₂
    change y.val.2 * ψ y.val.1 = -(x.val.2 * ψ x.val.1)
    rw [h₁, h₂, neg_mul]
  have hTransfer : R.IsImaginaryCoverTransfer 𝔥 Φ Φ₀ ΦI η ηI := by
    intro x x₀ xI hx hh
    have hb : x.val.1 = xI.val.1 := (congrArg Prod.fst hx).trans hh
    have hz : (x.val.2 : ℂ) = (x₀.val.2 : ℂ) * (R.rhoShiftCharacter 𝔥 Φ₀ Φ xI.val.1 : ℂ) := by
      rw [← hh, rhoShiftCharacter_apply]
      exact congrArg (fun p : R.cartanSubgroup 𝔥 × ℂˣ => (p.2 : ℂ)) hx
    have hbase := rhoCoverCharacterToBase_apply hη x
    rw [hb] at hbase
    change (↑(xI.val.2 * ψ xI.val.1) : ℂ) = _
    simp only [ψ, MonoidHom.mul_apply, MonoidHom.comp_apply, Units.val_mul, coe_sqrtNorm]
    rw [realRootSignChangeCharacter_apply h𝔥, hbase, Units.val_div_eq_div_val, hz]
    simp only [inv_div]
    field_simp [Units.ne_zero]
  refine ⟨ηI, hGenuine, ?_, hTransfer⟩
  intro xI
  obtain ⟨x₀, hx₀⟩ := R.rhoCoverProjection_surjective 𝔥 Φ₀ xI.val.1
  let x : R.rhoCover 𝔥 Φ :=
    rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan h𝔥) hΦ₀ hΦ x₀
  have h := hTransfer x x₀ xI rfl hx₀
  dsimp only at h
  rw [← realRootSignChangeCharacter_apply h𝔥] at h
  rw [h, norm_mul, norm_mul, hUnit, norm_inv, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), ← norm_rhoCoverSecond_eq_of_subset hsub x₀ xI hx₀,
    div_self (norm_ne_zero_iff.mpr (Units.ne_zero _)), norm_realRootSignChangeCharacter]
  simp

end Langlands.RealReductive.RealReductiveGroup
