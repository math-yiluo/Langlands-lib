import Langlands.Endoscopy.LieTrace.ConicGermReduction
import Langlands.Endoscopy.LieTrace.IntegralSl2WeightsProof
import Langlands.Endoscopy.LieKernel.CartanSaturationWeights
import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialChart
import Langlands.HarmonicAnalysis.UnitConjugation.CenterOrthogonalFourier
import Langlands.Galois.Local.AbsoluteDefinitions

/-! # Inner actions preserve the invariant pairing -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace.ConicGerm
open Filter LieAlgebra MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open scoped _root_.Topology

section Normed
open NormedSpace Metric
variable {F : Type} [NontriviallyNormedField F] [CharZero F]
  {E : Type} [NormedAddCommGroup E] [NormedSpace F E] [CompleteSpace E]

private theorem sum_apply {D : E →L[F] E} (hd : D ∈ eball 0 (expSeries F (E →L[F] E)).radius)
    (x : E) : HasSum (fun n : ℕ => ((n.factorial : F)⁻¹) • ((D ^ n) x)) (exp D x) := by
  let g := ContinuousLinearMap.apply F E x
  simpa only [Function.comp_def, map_smul, g, ContinuousLinearMap.apply_apply] using
    (expSeries_hasSum_exp_of_mem_ball' D hd).map g g.continuous

private theorem exp_preserves [CompleteSpace F] [FiniteDimensional F E]
    (β : LinearMap.BilinForm F E) (D : E →L[F] E) (h : ∀ y z, β (D y) z = -β y (D z))
    (hd : D ∈ eball 0 (expSeries F (E →L[F] E)).radius) (y z : E) :
    β (exp D y) (exp D z) = β y z := by
  have hneg : -D ∈ eball 0 (expSeries F (E →L[F] E)).radius := by
    simpa [Metric.mem_eball] using hd
  have hadj (u : E) : β (exp D y) u = β y (exp (-D) u) := by
    have hp (n : ℕ) (v : E) : β ((D ^ n) y) v = β y (((-D) ^ n) v) := by
      induction n generalizing v with
      | zero => simp
      | succ n ih =>
        rw [pow_succ' D, pow_succ (-D), mul_apply_eq_comp,
          mul_apply_eq_comp, h, ih, neg_apply, map_neg, map_neg]
    have hl := (sum_apply hd y).map (β.flip u) (β.flip u).continuous_of_finiteDimensional
    have hr := (sum_apply hneg u).map (β y) (β y).continuous_of_finiteDimensional
    apply hl.unique
    simp only [Function.comp_def, map_smul] at hr ⊢
    change HasSum (fun n : ℕ => (n.factorial : F)⁻¹ • β ((D ^ n) y) u) _
    simp only [hp]
    exact hr
  have hinv : exp (-D) * exp D = 1 := by
    rw [← exp_add_of_commute_of_mem_ball (Commute.refl D).neg_left hneg hd, neg_add_cancel, exp_zero]
  rw [hadj, ← mul_apply_eq_comp, hinv, one_apply_eq_self]

private theorem small_exp_preserves [IsUltrametricDist F] [CompleteSpace F] [FiniteDimensional F E]
    (β : LinearMap.BilinForm F E) (b : E →L[F] E →L[F] E)
    (h : ∀ x y z, β (b x y) z = -β y (b x z)) :
    ∀ᶠ x in 𝓝 (0 : E), ∀ g : E → E,
      (∀ y, HasSum (fun n : ℕ => ((n.factorial : F)⁻¹) • ((b x ^ n) y)) (g y)) →
      ∀ y z, β (g y) (g z) = β y z := by
  have hb : ∀ᶠ x in 𝓝 (0 : E), b x ∈ eball 0 (expSeries F (E →L[F] E)).radius := by
    have ht := b.continuous.tendsto (0 : E)
    rw [map_zero] at ht
    exact ht (eball_mem_nhds _ (exponentialPositiveRadius F _))
  filter_upwards [hb] with x hx g hg y z
  rw [(hg y).unique (sum_apply hx y), (hg z).unique (sum_apply hx z)]
  exact exp_preserves β (b x) (h x) hx y z

end Normed

section Lie
variable {F : Type} [Field F] [CharZero F] {Y : Type} [LieRing Y] [LieAlgebra F Y]
  [FiniteDimensional F Y] {β : LinearMap.BilinForm F Y}

theorem triple_preserves (hβ : β.lieInvariant Y) {h e f : Y} (ht : IsSl2Triple h e f)
    (t : Fˣ) (g : Y ≃ₗ⁅F⁆ Y)
    (hg : ∀ (y : Y) (m : ℤ), ⁅h,y⁆ = (m : F) • y → g y = ((t : F) ^ m) • y) :
    ∀ y z, β (g y) (g z) = β y z := by
  have hspan (y : Y) : y ∈ ⨆ i : ℤ, (ad F Y h).eigenspace (i : F) := by
    rw [LieKernel.CartanSaturation.triple_weight_span integralSl2Weights ht]
    exact Submodule.mem_top
  intro y
  refine Submodule.iSup_induction _ (motive := fun y => ∀ z, β (g y) (g z) = β y z)
    (hspan y) ?_ (by simp) (fun _ _ ha hb z => by simp only [map_add, LinearMap.add_apply, ha, hb])
  intro i x hx z
  have hi : ⁅h,x⁆ = (i : F) • x := Module.End.mem_eigenspace_iff.mp hx
  refine Submodule.iSup_induction _ (motive := fun z => β (g x) (g z) = β x z)
    (hspan z) ?_ (by simp) (fun _ _ ha hb => by simp only [map_add, ha, hb])
  intro j w hw
  have hj : ⁅h,w⁆ = (j : F) • w := Module.End.mem_eigenspace_iff.mp hw
  have hz := hβ h x w
  rw [hi, hj, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at hz
  rw [hg x i hi, hg w j hj, map_smul β, LinearMap.smul_apply, map_smul,
    smul_smul, ← zpow_add₀ t.ne_zero]
  by_cases hij : i + j = 0
  · rw [hij, zpow_zero, one_smul]
  have hne : (i : F) + j ≠ 0 := by exact_mod_cast hij
  have hv : β x w = 0 := (mul_eq_zero.mp (show ((i : F) + j) * β x w = 0 by
    rw [add_mul, hz, neg_add_cancel])).resolve_left hne
  rw [hv, smul_zero]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [TopologicalSpace Y] [IsModuleTopology F Y]

attribute [local instance 100] LieRing.ofAssociativeRing

theorem inner_preserves (hβ : β.lieInvariant Y) :
    ∀ᶠ x in 𝓝 (0 : Y), ∀ g : Y ≃ₗ⁅F⁆ Y,
      (∀ y, HasSum (fun n : ℕ => (n.factorial : F)⁻¹ • ((ad F Y x ^ n) y)) (g y)) →
      ∀ y z, β (g y) (g z) = β y z := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have := IsModuleTopology.isTopologicalAddGroup F Y
  have := IsModuleTopology.toContinuousSMul F Y
  let d := (Module.finBasis F Y).equivFun
  let e : Y ≃ₜ (Fin (Module.finrank F Y) → F) :=
    { d.toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap d.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap d.symm.toLinearMap }
  let n := NormedAddCommGroup.induced Y _ d d.injective
  let m := n.toMetricSpace.replaceTopology e.isEmbedding.eq_induced
  let nY : NormedAddCommGroup Y := { n with toMetricSpace := m, dist_eq := n.dist_eq }
  let : NormedSpace F Y := ⟨fun c x => by
    change ‖d (c • x)‖ ≤ ‖c‖ * ‖d x‖
    rw [map_smul, norm_smul]⟩
  have := FiniteDimensional.proper F Y
  let b : Y →L[F] Y →L[F] Y :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (ad F Y).toLinearMap).toContinuousLinearMap
  filter_upwards [small_exp_preserves β b hβ] with x hx g hg
  apply hx g
  intro y
  have he (k : ℕ) : (b x ^ k) y = (ad F Y x ^ k) y := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ' (ad F Y x), mul_apply_eq_comp,
        Module.End.mul_apply, ih]; rfl
  simpa only [he] using hg y

variable [MeasurableSpace Y] [BorelSpace Y]

omit [CharZero F] in
/-- Fourier transformation commutes with pullback by any of the isometries. -/
theorem fourier_action (ψ : UnitaryAdditiveCharacter F) (hs : β.IsSymm)
    (hn : β.Nondegenerate) (dY : AdditiveHaarMeasure Y)
    (g : Y ≃ₗ⁅F⁆ Y) (hg : ∀ y z, β (g y) (g z) = β y z)
    (f b : SchwartzBruhat Y) (he : ∀ x, b x = f (g x)) (y : Y) :
    pairingFourierSB ψ hs hn dY b y = pairingFourierSB ψ hs hn dY f (g y) := by
  have := IsModuleTopology.isTopologicalAddGroup F Y
  have := IsModuleTopology.toContinuousSMul F Y
  let e := g.toLinearEquiv
  let a : Y ≃ₜ Y :=
    { e.toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }
  have hd := det_mul_self_of_preserves hn e hg
  have hχ : distribHaarChar F (LinearEquiv.det e) = 1 := by
    have hχsq : distribHaarChar F (LinearEquiv.det e) * distribHaarChar F (LinearEquiv.det e) = 1 := by
      rw [← map_mul, hd, map_one]
    apply NNReal.eq
    have h : (distribHaarChar F (LinearEquiv.det e) : ℝ) *
        (distribHaarChar F (LinearEquiv.det e) : ℝ) = 1 := by exact_mod_cast hχsq
    exact (mul_self_inj_of_nonneg (distribHaarChar F _).coe_nonneg zero_le_one).mp (by simpa using h)
  have hm : dY.measure.map a = dY.measure := by
    change dY.measure.map e = dY.measure
    rw [map_linearEquiv_addHaar, hχ, inv_one, one_smul]
  rw [pairingFourierSB_apply, pairingFourierSB_apply]
  conv_rhs => rw [← hm, a.measurableEmbedding.integral_map]
  apply integral_congr_ae
  filter_upwards with x
  change _ = (ψ (β (g y) (g x)) : ℂ) * f (g x)
  rw [hg, he]

end Lie

end Langlands.Endoscopy.LieTrace.ConicGerm
