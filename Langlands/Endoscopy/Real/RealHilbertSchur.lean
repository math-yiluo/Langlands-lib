import Langlands.Representation.Archimedean.SquareIntegrableCoefficients
import Langlands.Representation.Archimedean.UnitaryHilbertSquareIntegrability
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Orthogonality for arbitrary Hilbert space coefficients -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Langlands.Archimedean
open Langlands.Archimedean.FormalAdjointCommutant
open scoped InnerProductSpace InnerProduct Topology ComplexConjugate
namespace Langlands.Endoscopy.Real.HilbertSchur

variable {G E : Type*} [Group G] [MeasurableSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : G →* (E →L[ℂ] E)) (μ : Measure G)
local notation "L₂" => Lp ℂ 2 μ

variable (h : ∀ x y : E, MemLp ((fun g => ⟪x,π g y⟫_ℂ)) 2 μ)

private def coefficientLinear (x : E) (hx : ∀ y, MemLp ((fun g => ⟪x,π g y⟫_ℂ)) 2 μ) : E →ₗ[ℂ] L₂ where
  toFun y := (hx y).toLp _
  map_add' y z := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall fun g => by simp [inner_add_right])
  map_smul' c y := by
    change (hx (c • y)).toLp _ = c • (hx y).toLp _
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall fun g => by simp [inner_smul_right])

/-- The coefficient map for a fixed left vector, made continuous by the closed graph theorem. -/
def coefficientMap (h : ∀ x y : E, MemLp ((fun g => ⟪x,π g y⟫_ℂ)) 2 μ) (x : E) : E →L[ℂ] L₂ :=
  ContinuousLinearMap.ofSeqClosedGraph (g := coefficientLinear π μ x (h x)) (by
    intro u y f hu hf
    obtain ⟨s,hs,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
    apply Lp.ext
    refine Filter.EventuallyEq.trans ?_ (h x y).coeFn_toLp.symm
    have hd : ∀ᵐ g ∂μ, ∀ n : ℕ, ((h x (u n)).toLp _ : G → ℂ) g = ⟪x,π g (u n)⟫_ℂ :=
      ae_all_iff.mpr fun n => (h x (u n)).coeFn_toLp
    filter_upwards [hlim,hd] with g hg he
    apply tendsto_nhds_unique hg
    change Tendsto (fun n => ((h x (u (s n))).toLp _ : G → ℂ) g) _ _
    simp_rw [he]
    exact (((continuous_const.inner (π g).continuous).tendsto y).comp hu).comp hs.tendsto_atTop)

theorem coefficientMap_ae (x y : E) :
    (coefficientMap π μ h x y : G → ℂ) =ᵐ[μ] (fun g => ⟪x,π g y⟫_ℂ) := (h x y).coeFn_toLp

theorem coefficientMap_inner (x y z w : E) :
    ⟪coefficientMap π μ h x y,coefficientMap π μ h z w⟫_ℂ =
      ∫ g, conj ⟪x,π g y⟫_ℂ * ⟪z,π g w⟫_ℂ ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coefficientMap_ae π μ h x y,coefficientMap_ae π μ h z w] with g hx hz
  rw [hx,hz,RCLike.inner_apply,mul_comm]

variable (hu : ∀ g x y, ⟪π g x,π g y⟫_ℂ = ⟪x,y⟫_ℂ) (hi : IsTopologicallyIrreducible π)
  [MeasurableMul G] [μ.IsMulRightInvariant]

private theorem translate (g : G) (x y : E) : coefficientMap π μ h x (π g y) =
    Lp.compMeasurePreserving (· * g) (measurePreserving_mul_right μ g) (coefficientMap π μ h x y) := by
  change (h x (π g y)).toLp _ = Lp.compMeasurePreserving (· * g) _ ((h x y).toLp _)
  rw [Lp.toLp_compMeasurePreserving]
  exact MemLp.toLp_congr _ _ (.of_forall fun t => by
    simp [Function.comp_apply,map_mul,mul_apply_eq_comp])

include hu hi in
private theorem scalar (x z : E) : ∃ c : ℂ, ∀ y w : E,
    ⟪coefficientMap π μ h x y,coefficientMap π μ h z w⟫_ℂ = c * ⟪y,w⟫_ℂ := by
  let A := coefficientMap π μ h x
  let B := coefficientMap π μ h z
  have hinv (g : G) (y w : E) : ⟪A (π g y),B (π g w)⟫_ℂ = ⟪A y,B w⟫_ℂ := by
    dsimp only [A,B]
    rw [translate,translate]
    let T : L₂ →ₗᵢ[ℂ] L₂ := Lp.compMeasurePreservingₗᵢ ℂ (· * g) (measurePreserving_mul_right μ g)
    exact T.inner_map_map _ _
  let T := A† ∘L B
  have hT (g : G) : Commute T (π g) := by
    apply ContinuousLinearMap.ext
    intro w
    change T (π g w) = π g (T w)
    apply ext_inner_left ℂ
    intro y
    rw [FormalAdjointCommutant.inner_map_right π hu]
    change ⟪y,(A†) (B (π g w))⟫_ℂ = ⟪π g⁻¹ y,(A†) (B w)⟫_ℂ
    rw [A.adjoint_inner_right,A.adjoint_inner_right,← hinv g (π g⁻¹ y) w]
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one]
    rfl
  obtain ⟨c,hc⟩ := exists_eq_scalar_of_unitary_commute π hu hi T hT
  refine ⟨c,fun y w => ?_⟩
  change ⟪A y,B w⟫_ℂ = _
  rw [← A.adjoint_inner_right]
  change ⟪y,T w⟫_ℂ = _
  rw [hc,smul_apply,ContinuousLinearMap.id_apply,inner_smul_right]

variable [MeasurableInv G] [μ.IsInvInvariant]

include hu in
omit [MeasurableMul G] [μ.IsMulRightInvariant] in
private theorem swap (x y z w : E) :
    ⟪coefficientMap π μ h x y,coefficientMap π μ h z w⟫_ℂ =
      ⟪coefficientMap π μ h w z,coefficientMap π μ h y x⟫_ℂ := by
  rw [coefficientMap_inner,coefficientMap_inner,← integral_inv_eq_self (μ := μ)
    (fun g => conj ⟪x,π g y⟫_ℂ * ⟪z,π g w⟫_ℂ)]
  apply integral_congr_ae
  filter_upwards with g
  rw [FormalAdjointCommutant.inner_map_right π hu g⁻¹,FormalAdjointCommutant.inner_map_right π hu g⁻¹,
    inv_inv,inner_conj_symm,inner_conj_symm,mul_comm]

include hu hi in
/-- The dimension factor for the Haar measure is obtained from one diagonal coefficient. -/
theorem orthogonality {v : E} (hv : v ≠ 0) (x y z w : E) :
    ⟪coefficientMap π μ h x y,coefficientMap π μ h z w⟫_ℂ =
      (⟪coefficientMap π μ h v v,coefficientMap π μ h v v⟫_ℂ / ⟪v,v⟫_ℂ ^ 2) *
        ⟪z,x⟫_ℂ * ⟪y,w⟫_ℂ := by
  obtain ⟨a,ha⟩ := scalar π μ h hu hi x z
  obtain ⟨b,hb⟩ := scalar π μ h hu hi v v
  have hne : ⟪v,v⟫_ℂ ≠ 0 := by simp [hv]
  have hab : a * ⟪v,v⟫_ℂ = b * ⟪z,x⟫_ℂ := by
    rw [← ha,swap π μ h hu,hb]
  rw [ha,hb,sq,mul_div_mul_right _ _ hne,div_mul_eq_mul_div,← hab,mul_div_cancel_right₀ _ hne]

/-- Squared norm of a diagonal coefficient divided by the fourth power of the vector norm. -/
def schurFactor (h : ∀ x y : E, MemLp ((fun g => ⟪x,π g y⟫_ℂ)) 2 μ) (v : E) : ℂ :=
  ⟪coefficientMap π μ h v v,coefficientMap π μ h v v⟫_ℂ / ⟪v,v⟫_ℂ ^ 2

include hu hi in
theorem coefficientMap_norm {v : E} (hv : v ≠ 0) (x y : E) :
    ‖coefficientMap π μ h x y‖ = Real.sqrt ‖schurFactor π μ h v‖ * ‖x‖ * ‖y‖ := by
  have he : ⟪coefficientMap π μ h x y,coefficientMap π μ h x y⟫_ℂ =
      schurFactor π μ h v * ⟪x,x⟫_ℂ * ⟪y,y⟫_ℂ := orthogonality π μ h hu hi hv x y x y
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  have hn := congrArg norm he
  rw [mul_pow,mul_pow,Real.sq_sqrt (norm_nonneg _)]
  simpa only [inner_self_eq_norm_sq_to_K,norm_mul,norm_pow,RCLike.norm_ofReal,abs_norm] using hn

include h in
omit [MeasurableMul G] [μ.IsMulRightInvariant] [MeasurableInv G] [μ.IsInvInvariant] in
theorem integrable_product (x y z w : E) :
    Integrable (fun g => conj ⟪x,π g y⟫_ℂ * ⟪z,π g w⟫_ℂ) μ := by
  apply (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (coefficientMap π μ h x y)
    (coefficientMap π μ h z w)).congr
  filter_upwards [coefficientMap_ae π μ h x y,coefficientMap_ae π μ h z w] with g hx hz
  rw [hx,hz,RCLike.inner_apply,mul_comm]

include h hu hi in
theorem integral_product {v : E} (hv : v ≠ 0) (x y z w : E) :
    (∫ g, conj ⟪x,π g y⟫_ℂ * ⟪z,π g w⟫_ℂ ∂μ) =
      schurFactor π μ h v * ⟪z,x⟫_ℂ * ⟪y,w⟫_ℂ := by
  rw [← coefficientMap_inner π μ h]
  exact orthogonality π μ h hu hi hv x y z w

include h hu hi in
theorem integral_norm_product_le {v : E} (hv : v ≠ 0) (x y z w : E) :
    (∫ g, ‖conj ⟪x,π g y⟫_ℂ * ⟪z,π g w⟫_ℂ‖ ∂μ) ≤
      ‖schurFactor π μ h v‖ * (‖x‖ * ‖y‖) * (‖z‖ * ‖w‖) := by
  let N (x y : E) := (h x y).norm.toLp _
  have hn (x y : E) : ‖N x y‖ = ‖coefficientMap π μ h x y‖ := by
    change ‖(h x y).norm.toLp _‖ = ‖(h x y).toLp _‖
    rw [Lp.norm_toLp,Lp.norm_toLp,eLpNorm_norm _ (h x y).aestronglyMeasurable]
  have he : (∫ g, ‖conj ⟪x,π g y⟫_ℂ * ⟪z,π g w⟫_ℂ‖ ∂μ) = ⟪N x y,N z w⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(h x y).norm.coeFn_toLp,(h z w).norm.coeFn_toLp] with g hx hz
    change _ = ⟪((h x y).norm.toLp _ : G → ℝ) g,((h z w).norm.toLp _ : G → ℝ) g⟫_ℝ
    rw [hx,hz,Real.inner_apply,norm_mul,RCLike.norm_conj,mul_comm]
  rw [he]
  apply (real_inner_le_norm _ _).trans
  rw [hn,hn,coefficientMap_norm π μ h hu hi hv,coefficientMap_norm π μ h hu hi hv]
  apply le_of_eq
  generalize ha : ‖schurFactor π μ h v‖ = a
  have h0 : 0 ≤ a := ha ▸ norm_nonneg _
  calc
    _ = (Real.sqrt a)^2 * (‖x‖ * ‖y‖) * (‖z‖ * ‖w‖) := by rw [sq]; ac_rfl
    _ = _ := by rw [Real.sq_sqrt h0]

end Langlands.Endoscopy.Real.HilbertSchur
