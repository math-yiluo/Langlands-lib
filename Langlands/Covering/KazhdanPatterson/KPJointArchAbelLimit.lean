import Langlands.Covering.KazhdanPatterson.KPJointAbelBoundary
import Langlands.Covering.KazhdanPatterson.KPJointJordanLogMass

/-! # The archimedean limit of the weighted Abel integral -/
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj NNReal Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
open Langlands.TraceFormula Langlands.Global.RestrictionSplitCentre
open Langlands.QuotientIntegration
open scoped _root_.Topology
open _root_.MeasureTheory.Measure Metric
variable (F : Type) [Field F] [NumberField F] (w : InfinitePlace F)
local notation "A" => Adeles F
local notation "L" => InfiniteCompletion F w
private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : T2Space (Adeles F) := adeles_t2Space F
private local instance : MeasurableSpace (InfiniteCompletion F w) := borel _
private local instance : BorelSpace (InfiniteCompletion F w) := ⟨rfl⟩
private local instance : ProperSpace (InfiniteCompletion F w) := by
  let : NontriviallyNormedField (InfiniteCompletion F w) :=
    Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
  exact ProperSpace.of_locallyCompactSpace (InfiniteCompletion F w)
private local instance : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
private local instance : SecondCountableTopology (InfiniteCompletion F w) :=
  infiniteCompletion_secondCountableTopology F w
local notation "P" => infiniteProjection F w
local notation "B" => ball (0 : L) 1
private local instance : MeasurableSpace (Adeles F) := borel _
private local instance : BorelSpace (Adeles F) := ⟨rfl⟩
variable (ρ : Measure (Adeles F)) [IsAddHaarMeasure ρ]
    (σ : Measure (InfiniteCompletion F w)) [IsAddHaarMeasure σ]
local notation "𝕜" => CommRingCat.of F
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) 𝕜
local notation "H" => AdelicGroupPoints F G
local notation "𝓕" => family F 2
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
attribute [local irreducible] family
variable {K : Subgroup (AdelicGroupPoints F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (family F 2).i (family F 2).ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F (family F 2).i (family F 2).ν ∅))
local notation "v" => (Sum.inl w : Place F)
local notation "M" => Langlands.GeneralLinear 2 L
local notation "Z" => abelPlaceHeight F hK hρ v
local notation "U" => abelRegularWeight F hK hρ v
local notation "W" => Langlands.GeneralLinear.permutation 2 (L) Fin.revPerm
local notation "ℓ" => jordanLocalLog F w

theorem abelPlaceLog_infinite (x : Lˣ) : abelPlaceLog F v x = ℓ x.val :=
  (jordanLocalLog_unit F w x).symm

private theorem uniform_chart_bound {E N : Type} [PseudoMetricSpace E] [Zero E] [ProperSpace E]
    [TopologicalSpace N] [Mul N] [ContinuousMul N] {Z₀ : N → ℝ} (hz : Continuous Z₀)
    {S : Set N} (hs : IsCompact S) {T : E → N} (ht : Continuous T) :
    ∃ C : ℝ, ∀ g ∈ S, ∀ z ∈ closedBall (0 : E) 1, |Z₀ g + Z₀ (T z * g)| ≤ C := by
  have h : Continuous (fun p : N × E => |Z₀ p.1 + Z₀ (T p.2 * p.1)|) :=
    ((hz.comp continuous_fst).add (hz.comp ((ht.comp continuous_snd).mul continuous_fst))).abs
  obtain ⟨C,hC⟩ := (hs.prod (isCompact_closedBall (0 : E) 1)).bddAbove_image h.continuousOn
  exact ⟨C,fun g hg z hz => hC (mem_image_of_mem _ (show (g,z) ∈ S ×ˢ closedBall (0 : E) 1 from
    ⟨hg,hz⟩))⟩

/-- Switching between the two expressions at equal radii bounds the full
weight by a fixed constant plus the absolute logarithm. -/
theorem exists_abelRegularWeight_bound {S : Set M} (hs : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ S, ∀ d : Lˣ, ‖d.val‖ ≤ 1 → ∀ x : L, x ≠ 0 →
      |U d x g| ≤ C + |ℓ x| := by
  have hz : Continuous (Z : M → ℝ) := continuous_abelPlaceHeight F hK hρ v
  obtain ⟨a,ha⟩ := uniform_chart_bound hz hs
    (show Continuous (fun z : L => W * splitShear z) from continuous_const.mul continuous_splitShear)
  obtain ⟨b,hb⟩ := uniform_chart_bound hz hs (show Continuous (abelLowerShear : L → M) from continuous_abelLowerShear)
  refine ⟨max |a| |b|, (abs_nonneg a).trans (le_max_left _ _),fun g hg d hd x hx => ?_⟩
  rcases le_total ‖x‖ ‖d.val‖ with h|h
  · have h₁ : ‖(d⁻¹).val * x‖ ≤ 1 := by
      rw [norm_mul,Units.val_inv_eq_inv_val,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr d.ne_zero),mul_one]
      exact h
    have h₂ : |ℓ d.val| ≤ |ℓ x| := by
      rw [jordanLocalLog,jordanLocalLog,abs_of_nonpos (Real.log_nonpos (by positivity)
        (pow_le_one₀ (norm_nonneg _) hd))]
      exact (neg_le_neg (Real.log_le_log (pow_pos (norm_pos_iff.mpr hx) _)
        (pow_le_pow_left₀ (norm_nonneg _) h _))).trans (neg_le_abs _)
    rw [abelRegularWeight,abelPlaceLog_infinite,← mul_assoc]
    exact (abs_sub _ _).trans (add_le_add ((ha g hg _ (mem_closedBall_zero_iff.mpr h₁)).trans
      ((le_abs_self _).trans (le_max_left _ _))) h₂)
  · let y := Units.mk0 x hx
    have h₁ : ‖d.val * (y⁻¹).val‖ ≤ 1 := by
      rw [norm_mul,Units.val_inv_eq_inv_val,norm_inv,mul_inv_le_iff₀ (norm_pos_iff.mpr y.ne_zero),one_mul]
      exact h
    change |U d y.val g| ≤ _
    rw [abelRegularWeight_eq_boundary,abelBoundaryWeight,abelPlaceLog_infinite]
    exact (abs_sub _ _).trans (add_le_add ((hb g hg _ (mem_closedBall_zero_iff.mpr h₁)).trans
      ((le_abs_self _).trans (le_max_right _ _))) (le_refl _))

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (κ : Measure X) [IsFiniteMeasure κ]
local notation "Y" => A × X
local notation "μ₀" => ρ.prod κ

/-- The infinite-place weighted integral with local relative difference `d`
and a compact family of base matrices. -/
def archAbelIntegral (g : X → M) (d : Lˣ) (f : Y → ℂ) : ℂ :=
  ∫ p, (U d (P p.1) (g p.2) : ℂ) * f p ∂(μ₀)

private theorem boundary_integral {g : X → M} (hg : Continuous g) {f : Y → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f) (h : JordanArchCancellation F w σ f) :
    (∫ p, ((2 * Z (g p.2) - ℓ (P p.1) : ℝ) : ℂ) * f p ∂(μ₀)) = -jordanLogMass F w ρ κ f := by
  let c : X → ℂ := fun k => ((2 * Z (g k) : ℝ) : ℂ)
  have h₁ : Continuous c := Complex.continuous_ofReal.comp
    (continuous_const.mul ((continuous_abelPlaceHeight F hK hρ v).comp hg))
  have hi : Integrable (fun p : Y => c p.2 * f p) (μ₀) :=
    ((h₁.comp continuous_snd).mul hf).integrable_of_hasCompactSupport hc.mul_left
  have hj := integrable_jordanLogMass F w ρ σ κ hf hc
  have he : (∫ p : Y, c p.2 * f p ∂(μ₀)) = 0 := by
    rw [integral_prod_symm _ hi]
    have hh (k : X) : (∫ x, c k * f (x,k) ∂ρ) = 0 := by
      rw [integral_const_mul, integral_eq_zero_of_jordanArchCancellation F w ρ σ h k,mul_zero]
      apply (hf.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      exact HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image continuous_fst)
        (fun x hx => ⟨(x,k),subset_tsupport f hx,rfl⟩)
    simp only [hh,integral_zero]
  simp_rw [Complex.ofReal_sub,sub_mul]
  rw [integral_sub hi hj,he,zero_sub]
  rfl

/-- At the scalar boundary the compact-parameter height cancels. Only the
negative logarithmic mass remains. -/
theorem tendsto_archAbelIntegral {Idx : Type*} {l : Filter Idx} [l.IsCountablyGenerated]
    {g : X → M} (hg : Continuous g) {d : Idx → Lˣ} (hd : Tendsto (fun i => (d i).val) l (𝓝 0))
    {f : Idx → Y → ℂ} {f₀ u : Y → ℂ} (hu : Continuous u) (huc : HasCompactSupport u)
    (hbound : ∀ᶠ i in l, Continuous (f i) ∧ ∀ p, ‖f i p‖ ≤ ‖u p‖)
    (hlim : ∀ p, Tendsto (fun i => f i p) l (𝓝 (f₀ p)))
    (hf : Continuous f₀) (hc : HasCompactSupport f₀) (h : JordanArchCancellation F w σ f₀) :
    Tendsto (fun i => archAbelIntegral F w ρ hK hρ κ g (d i) (f i)) l
      (𝓝 (-jordanLogMass F w ρ κ f₀)) := by
  obtain ⟨C,hC,hm⟩ := exists_abelRegularWeight_bound F w hK hρ (isCompact_range hg)
  have hne : ∀ᵐ p ∂(μ₀), P p.1 ≠ 0 :=
    quasiMeasurePreserving_fst.ae (ae_infiniteProjection_ne_zero F w ρ σ)
  let B₀ : Y → ℝ := fun p => C * ‖u p‖ + ‖(ℓ (P p.1) : ℂ) * u p‖
  have hi : Integrable B₀ (μ₀) := ((hu.integrable_of_hasCompactSupport
    («μ» := (μ₀)) huc).norm.const_mul C).add (integrable_jordanLogMass F w ρ σ κ hu huc).norm
  rw [← boundary_integral F w ρ σ hK hρ κ hg hf hc h]
  unfold archAbelIntegral
  refine tendsto_integral_filter_of_dominated_convergence B₀ ?_ ?_ hi ?_
  · filter_upwards [hbound] with i hi
    have hZ : Continuous (Z : M → ℝ) := continuous_abelPlaceHeight F hK hρ v
    have hT : Continuous (fun p : Y => splitShear (((d i)⁻¹).val * P p.1)) :=
      continuous_splitShear.comp (continuous_const.mul ((continuous_infiniteProjection F w).comp continuous_fst))
    have hG := hg.comp (continuous_snd (X := A))
    exact ((Complex.continuous_ofReal.comp (((hZ.comp hG).add
      (hZ.comp ((continuous_const (y := W)).mul (hT.mul hG)))).sub continuous_const)).mul hi.1).aestronglyMeasurable
  · have hd' : ∀ᶠ i in l, ‖(d i).val‖ < 1 := hd.norm.eventually (gt_mem_nhds (by simp))
    filter_upwards [hbound,hd'] with i hf' hdi
    filter_upwards [hne] with p hp
    unfold B₀
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,← add_mul]
    exact mul_le_mul (hm _ (mem_range_self p.2) _ hdi.le _ hp) (hf'.2 p)
      (norm_nonneg _) (add_nonneg hC (abs_nonneg _))
  · filter_upwards [hne] with p hp
    let x := Units.mk0 (P p.1) hp
    have ht := tendsto_abelRegularWeight F hK hρ v hd
      (tendsto_const_nhds (x := x)) (tendsto_const_nhds (x := g p.2))
    rw [abelPlaceLog_infinite] at ht
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul (hlim p)

end Langlands.KazhdanPatterson.RankTwoMoments
