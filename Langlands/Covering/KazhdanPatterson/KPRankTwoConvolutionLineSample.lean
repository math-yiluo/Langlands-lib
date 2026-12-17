import Langlands.Covering.KazhdanPatterson.KPRankTwoSampleTransform
import Langlands.Global.AdelicInducedConvolutionCovariance

noncomputable section
open Set MeasureTheory CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CompactlySupported
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints

variable {I : Type*}

section Algebra
variable {u v : I → ℝ → ℂ}

theorem SquareLocal.add (hu : SquareLocal u) (hv : SquareLocal v) :
    SquareLocal (fun i t => u i t + v i t) := by
  obtain ⟨B,hB,hb⟩ := hu
  obtain ⟨C,hC,hc⟩ := hv
  refine ⟨fun i => B i + C i, ?_, fun i => ⟨(norm_add_le _ _).trans
    (add_le_add (hb i).1 (hc i).1), fun t ht => ?_⟩⟩
  · refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) ?_ ((hB.add hC).mul_left 2)
    intro i
    dsimp
    nlinarith [sq_nonneg (B i - C i)]
  · dsimp only
    rw [add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add ((hb i).2 t ht) ((hc i).2 t ht))

theorem SquareLocal.sum {J : Type*} (s : Finset J) {f : J → I → ℝ → ℂ}
    (h : ∀ j, SquareLocal (f j)) : SquareLocal (fun i t => ∑ j ∈ s, f j i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, by simp, by simp⟩
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

theorem SquareLocal.mul_bounded (h : SquareLocal u) (a : I → ℂ) {M : ℝ}
    (ha : ∀ i, ‖a i‖ ≤ M) : SquareLocal (fun i t => u i t * a i) := by
  obtain ⟨B,hB,hb⟩ := h
  refine ⟨fun i => B i * M, by simpa only [mul_pow] using hB.mul_right (M ^ 2), fun i => ?_⟩
  have hn : 0 ≤ B i := (norm_nonneg _).trans (hb i).1
  constructor
  · rw [norm_mul]
    exact mul_le_mul (hb i).1 (ha i) (norm_nonneg _) hn
  · intro t ht
    rw [← sub_mul, norm_mul, mul_right_comm]
    exact mul_le_mul ((hb i).2 t ht) (ha i) (norm_nonneg _) (by positivity)

end Algebra

variable {F : Type} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact p K)
local notation "H" => AdelicGroupPoints F G
local notation "Λ" => ComplexCharacterParameter F P
local notation "haar" => (Measure.haar : Measure H)

/-- Kernel for evaluation at `y` along the complex line through `lam`, after
the change of variables `x = y * g` in the induced convolution. -/
def convolutionLineKernel (f : H → ℂ) (y : H) (lam : Λ) (z : ℂ) (x : H) : ℂ :=
  f (y⁻¹ * x) * Complex.exp (z * complexParameterPairing F P lam (hK.height x - hK.height y))

variable {v : I → AdelicGroupPoints F G → ℂ}

omit [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] in
theorem sampleTransform_convolutionLineKernel (f : H → ℂ) (y : H) (lam : Λ) (i : I) (z : ℂ) :
    sampleTransform (haar) (convolutionLineKernel hK f y lam) v i z =
      hK.inducedConvolution (z • lam) f (v i) y := by
  unfold sampleTransform IsIwasawaCompact.inducedConvolution
  rw [← integral_mul_left_eq_self _ y]
  apply integral_congr_ae
  filter_upwards with g
  rw [convolutionLineKernel, inv_mul_cancel_left, hK.inducedRightTranslate_eq_mul_exp_sub,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem LocalBessel.inducedConvolution (h : LocalBessel (haar) v) (f : C_c(H, ℂ)) (y : H) (lam : Λ) :
    SquareLocal (fun i (t : ℝ) => hK.inducedConvolution ((t : ℂ) • lam) f (v i) y) := by
  have hc : Continuous (fun x => complexParameterPairing F P lam (hK.height x - hK.height y)) :=
    (continuous_complexParameterPairing_apply lam).comp (hK.continuous_height.sub continuous_const)
  let k := convolutionLineKernel hK f y lam
  have hk : Continuous (fun z : ℂ × H => k z.1 z.2) := by
    have hh := hc.comp (continuous_snd (X := ℂ))
    unfold k convolutionLineKernel
    exact (f.continuous.comp (continuous_const.mul continuous_snd)).mul
      (Complex.continuous_exp.comp (continuous_fst.mul hh))
  have hC : IsCompact ((fun x => y * x) '' tsupport f) := f.hasCompactSupport.image
    (continuous_const.mul continuous_id)
  have h₀ (z : ℂ) (x : H) (hx : x ∉ (fun x => y * x) '' tsupport f) : k z x = 0 := by
    have hn : y⁻¹ * x ∉ tsupport f := fun hh => hx ⟨_,hh,mul_inv_cancel_left _ _⟩
    simp [k, convolutionLineKernel, image_eq_zero_of_notMem_tsupport hn]
  have hd (x : H) : Differentiable ℂ (fun z => k z x) := by
    unfold k convolutionLineKernel
    fun_prop
  simpa only [k, sampleTransform_convolutionLineKernel] using h.sample hC hk h₀ hd

/-- Fixed linear combinations of untwisted samples, with the twist unitary
and allowed to depend on the inducing index. -/
theorem LocalBessel.sampledCoordinates (h : LocalBessel (haar) v) (f : C_c(H, ℂ)) (lam : Λ)
    {m : ℕ} (y : Fin m → H) (a : Fin m → ℂ) (ω : I → H → ℂ) (hω : ∀ i x, ‖ω i x‖ = 1) :
    SquareLocal (fun i (t : ℝ) => ∑ r, ω i (y r) *
      hK.inducedConvolution ((t : ℂ) • lam) f (v i) (y r) * a r) := by
  have h' (r : Fin m) := (h.inducedConvolution hK f (y r) lam).mul_bounded
    (fun i => ω i (y r) * a r) (M := ‖a r‖) (fun i => by rw [norm_mul, hω, one_mul])
  have he := SquareLocal.sum Finset.univ h'
  simp_rw [← mul_assoc, mul_comm _ (ω _ _)] at he
  exact he

end Langlands.KazhdanPatterson.RankTwoMoments
