import Langlands.Endoscopy.LieTrace.ConeBox
import Langlands.Endoscopy.LieTrace.NormalSliceProof
import Langlands.Endoscopy.LieKernel.CartanSaturationDilation
import Langlands.Endoscopy.LieKernel.CartanSaturationRank
import Langlands.Endoscopy.Tempered.GermDilationProof

/-! # Graded transverse dilation and the ambient action -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace.Cone
open Filter Set MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Hecke.TestFunction
open LieAlgebra Module LieKernel.CartanSaturation ConicGerm
open scoped _root_.Topology NNReal

section Algebra
variable {F : Type} [Field F] {Y : Type} [LieRing Y] [LieAlgebra F Y]

lemma map_cone (g : Y ≃ₗ⁅F⁆ Y) {y : Y} (hy : y ∈ tripleCone Y) : g y ∈ tripleCone Y := by
  rcases hy with rfl | ⟨h, f, ht⟩
  · exact .inl (map_zero _)
  right
  refine ⟨g h, g f, ?_, ?_, ?_, ?_⟩
  · exact (map_ne_zero_iff g g.injective).mpr ht.h_ne_zero
  · rw [← LieEquiv.map_lie, ht.lie_e_f]
  · rw [← LieEquiv.map_lie, ht.lie_h_e_nsmul, map_nsmul]
  · rw [← LieEquiv.map_lie, ht.lie_h_f_nsmul, map_neg, map_nsmul]

variable [FiniteDimensional F Y]

lemma rank_lt (hd : 0 < finrank F Y) (z : Y) : finrank F (ad F Y z).range < finrank F Y := by
  by_cases h : z = 0
  · rw [h, map_zero, LinearMap.range_zero, finrank_bot]; exact hd
  have hk : (ad F Y z).ker ≠ ⊥ := by
    intro h0
    have hm : z ∈ (ad F Y z).ker := by rw [LinearMap.mem_ker]; exact lie_self z
    rw [h0, Submodule.mem_bot] at hm
    exact h hm
  have hp := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hk)
  have := (ad F Y z).finrank_range_add_finrank_ker
  omega

lemma det_sq [IsKilling F Y] (g : Y ≃ₗ⁅F⁆ Y) : LinearEquiv.det g.toLinearEquiv ^ 2 = 1 := by
  let b := finBasis F Y
  let K := killingForm F Y
  let G := g.toLinearEquiv.toLinearMap
  have he : K.comp G G = K := by
    exact LinearMap.ext fun x => LinearMap.ext fun y => killingForm_of_equiv_apply g x y
  have h := congrArg (fun L => (LinearMap.BilinForm.toMatrix b L).det) he
  simp only [LinearMap.BilinForm.toMatrix_comp b b, Matrix.det_mul,
    Matrix.det_transpose, LinearMap.det_toMatrix] at h
  have hk : (LinearMap.BilinForm.toMatrix b K).det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp (IsKilling.killingForm_nondegenerate F Y)
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, LinearEquiv.coe_det, Units.val_one]
  change LinearMap.det G ^ 2 = 1
  apply mul_right_cancel₀ hk
  rw [one_mul, sq, mul_right_comm]
  exact h

/-- The square scalar dilation followed by a triple automorphism. -/
def ambient (t : Fˣ) (g : Y ≃ₗ⁅F⁆ Y) : Y ≃ₗ[F] Y :=
  g.toLinearEquiv.trans (LinearEquiv.smulOfUnit (t ^ 2))

omit [FiniteDimensional F Y] in
lemma ambient_apply (t : Fˣ) (g : Y ≃ₗ⁅F⁆ Y) (y : Y) :
    ambient t g y = (t : F) ^ 2 • g y := by
  change ((↑(t ^ 2) : F) • g y) = _
  rw [Units.val_pow_eq_pow_val]

variable [CharZero F] [IsKilling F Y] [TopologicalSpace F] [IsTopologicalRing F] [T1Space F]
  [TopologicalSpace Y] [IsModuleTopology F Y] [T2Space Y]

/-- Choose the action on the ambient algebra and its transverse weights simultaneously. -/
lemma grade (D : Distribution Y) (hD : InnerActions F (ScalesOn D univ)) (t : Fˣ)
    {z : Y} (hz : z ∈ tripleCone Y) :
    ∃ (W : Submodule F Y) (b : Basis (Fin (finrank F W)) F W) (m : Fin (finrank F W) → ℕ)
      (g : Y ≃ₗ⁅F⁆ Y) (u : ℂ), ‖u‖ = 1 ∧ ScalesOn D univ g u ∧
      IsCompl (ad F Y z).range W ∧ (∑ i, m i) = finrank F (ad F Y z).range ∧
      (∀ w : W, ambient t g (z + w.val) = z + (dilate b m (t : F) w : Y)) ∧
      ∀ᶠ w in 𝓝 (0 : W), w ≠ 0 → z + w.val ∈ tripleCone Y →
        finrank F (ad F Y z).range < finrank F (ad F Y (z + w.val)).range := by
  have := IsModuleTopology.isTopologicalAddGroup F Y
  rcases hz with rfl | ⟨h,f,ht⟩
  · let W : Submodule F Y := ⊤
    let b := finBasis F W
    let m := fun _ : Fin (finrank F W) => 0
    refine ⟨W, b, m, LieEquiv.refl, 1, norm_one, ?_, by simp [W, isCompl_bot_top],
      by rw [map_zero, LinearMap.range_zero, finrank_bot]; simp [m], ?_, ?_⟩
    · intro a c _ _ he
      have : c = a := Hecke.TestFunction.ext he
      rw [this, one_mul]
    · have eq : dilate b m (t : F) = (t : F) ^ 2 • LinearMap.id := by
        apply b.ext
        intro i
        simp [dilate_basis, m]
      intro w
      rw [ambient_apply, eq]
      simp
    · filter_upwards with w hw hy
      rw [zero_add] at hy ⊢
      rcases hy with h0 | ⟨h, f, ht⟩
      · exact (hw (Subtype.ext h0)).elim
      have hr : (ad F Y w.val).range ≠ ⊥ := by
        intro hzero
        have hm : h ∈ (ad F Y w.val).range := ⟨f, ht.lie_e_f⟩
        rw [hzero, Submodule.mem_bot] at hm
        exact ht.h_ne_zero hm
      rw [map_zero, LinearMap.range_zero, finrank_bot]
      exact Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hr)
  obtain ⟨W, hc, ⟨b,m,hw⟩, hj⟩ := normalSlice (k := F) ht
  obtain ⟨g,hg,u,hu,hs⟩ := hD.2 h z f ht t⁻¹
  refine ⟨W, b, m, g, u, hu, hs, hc, transverse_weight_sum (ht.lie_h_e_smul F) hc b m hw, ?_, ?_⟩
  · have hge : (t : F) ^ 2 • g z = z := by
      have he : g z = ((t : F)⁻¹) ^ (2 : ℕ) • z := by
        simpa using hg z ((2 : ℕ) : ℤ) (by simpa using ht.lie_h_e_smul F)
      rw [he, smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ t.ne_zero), one_smul]
    have hgw : W.subtype.comp (dilate b m (t : F)) =
        (t : F) ^ 2 • (g.toLinearEquiv.toLinearMap.comp W.subtype) := by
      apply b.ext
      intro i
      rw [LinearMap.comp_apply, dilate_basis, map_smul]
      change (t : F) ^ (2 + m i) • (b i : Y) = (t : F) ^ 2 • g (b i : Y)
      have hgi : g (b i : Y) = (t : F) ^ m i • (b i : Y) := by
        rw [hg _ (-(m i : ℤ)) (by simpa using hw i), zpow_neg, zpow_natCast,
          Units.val_inv_eq_inv_val, inv_pow, inv_inv]
      rw [hgi, smul_smul, pow_add]
    intro w
    rw [ambient_apply, map_add, smul_add, hge]
    exact congrArg (z + ·) (LinearMap.congr_fun hgw w).symm
  · have hn : ∀ᶠ w in 𝓝 (0 : W), z + w.val ≠ 0 :=
      (continuous_const.add continuous_subtype_val).continuousAt.eventually_ne (by simpa using ht.e_ne_zero)
    filter_upwards [hn, (continuous_subtype_val.tendsto (0 : W)).eventually hj] with w hw hj'
    exact fun hw' hy => hj' w.property (fun h => hw' (Subtype.ext h)) (hy.resolve_left hw)

end Algebra

section Haar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

lemma factors (t : Fˣ) (ht : Tendsto (fun n : ℕ => (t : F)^n) atTop (𝓝 0))
    {r d : ℕ} (hr : r < d) {c u : ℂ} (hc : ‖c‖ ≤ ‖Tempered.dilationRadius t‖ ^ d)
    (hu : ‖u‖ = 1) :
    ∃ B : ℂ, ((↑(distribHaarChar F t ^ (2*d)) : ℝ) : ℂ) * B =
      ((↑(distribHaarChar F t ^ (2*d-r)) : ℝ) : ℂ) * u⁻¹ ∧ ‖B * c‖ < 1 := by
  let q := Tempered.dilationRadius t
  have hq : q ≠ 0 := Complex.ofReal_ne_zero.mpr (by exact_mod_cast
    (distribHaarChar_pos (A := F) (g := t)).ne')
  have hp : ‖q‖ < 1 := by
    apply tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
    have ht' := Tempered.GermDilation.tendsToZero (t := fun n => t^n) (by simpa using ht)
    simpa only [q, Tempered.dilationRadius, map_pow, NNReal.coe_pow, Complex.ofReal_pow] using ht'
  refine ⟨(q ^ r)⁻¹ * u⁻¹, ?_, ?_⟩
  · simp only [NNReal.coe_pow, Complex.ofReal_pow]
    change q ^ (2*d) * _ = q ^ (2*d-r) * _
    rw [← mul_assoc, ← pow_sub₀ _ hq (show r ≤ 2*d by omega)]
  · rw [norm_mul, norm_mul, norm_inv, norm_inv, hu, inv_one, mul_one, norm_pow,
      inv_mul_lt_iff₀ (pow_pos (norm_pos_iff.mpr hq) r), mul_one]
    exact hc.trans_lt (pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr hq) hp hr)

variable {Y : Type} [LieRing Y] [LieAlgebra F Y] [FiniteDimensional F Y]
  [TopologicalSpace Y] [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]

lemma ambient_map [IsKilling F Y] (μ : Measure Y) [μ.IsAddHaarMeasure] (t : Fˣ)
    (g : Y ≃ₗ⁅F⁆ Y) : μ.map (ambient t g).symm = distribHaarChar F t ^ (2 * finrank F Y) • μ := by
  have hg : distribHaarChar F (LinearEquiv.det g.toLinearEquiv) = 1 := by
    have he := congrArg (distribHaarChar F) (det_sq g)
    rw [map_pow, map_one] at he
    exact (pow_left_inj₀ zero_le zero_le (show (2 : ℕ) ≠ 0 by decide)).mp (by rwa [one_pow])
  have ha : LinearEquiv.det (ambient t g) = t ^ (2 * finrank F Y) * LinearEquiv.det g.toLinearEquiv := by
    apply Units.ext
    rw [LinearEquiv.coe_det, Units.val_mul, Units.val_pow_eq_pow_val, LinearEquiv.coe_det, pow_mul]
    have he : (ambient t g).toLinearMap = (t : F)^2 • g.toLinearEquiv.toLinearMap := by
      exact LinearMap.ext (ambient_apply t g)
    rw [he, LinearMap.det_smul]
  rw [map_linearEquiv_addHaar, LinearEquiv.det_symm, map_inv, map_inv, inv_inv, ha, map_mul,
    map_pow, hg, mul_one]

omit [BorelSpace Y] in
lemma transverse_map {z : Y} {W : Submodule F Y} (hc : IsCompl (ad F Y z).range W)
    (b : Basis (Fin (finrank F W)) F W) (m : Fin (finrank F W) → ℕ)
    (hs : ∑ i, m i = finrank F (ad F Y z).range) (t : Fˣ)
    [BorelSpace ((ad F Y z).range × W)]
    (ν : Measure ((ad F Y z).range × W)) [ν.IsAddHaarMeasure] :
    ν.map ((LinearEquiv.refl F (ad F Y z).range).prodCongr (dilationEquiv b m t.ne_zero)).symm =
      distribHaarChar F t ^ (2 * finrank F Y - finrank F (ad F Y z).range) • ν := by
  let P := (ad F Y z).range
  let C := (LinearEquiv.refl F P).prodCongr (dilationEquiv b m t.ne_zero)
  have he : LinearEquiv.det C = t ^ (2 * finrank F Y - finrank F P) := by
    apply Units.ext
    rw [LinearEquiv.coe_det, Units.val_pow_eq_pow_val]
    change (LinearMap.prodMap (LinearMap.id : End F P) (dilate b m (t : F))).det = _
    rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, det_dilate b m hc hs]
  have := IsModuleTopology.isTopologicalAddGroup F Y
  rw [map_linearEquiv_addHaar, LinearEquiv.det_symm, map_inv, map_inv, inv_inv, he, map_pow]

end Haar
end Langlands.Endoscopy.LieTrace.Cone
