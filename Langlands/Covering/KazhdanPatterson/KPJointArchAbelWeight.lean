import Langlands.Covering.KazhdanPatterson.KPJointArchAbelLimit

/-! # An archimedean weight defined on the entire diagonal torus -/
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

/-- The lower-shear formula, with the field inverse at zero. Its value for
`x = 0` is immaterial in additive integrals. -/
def archAbelWeight (d x : L) (g : M) : ℝ :=
  Z g + Z (abelLowerShear (d * x⁻¹) * g) - ℓ x

local notation "V" => archAbelWeight F w hK hρ

theorem archAbelWeight_zero (x : L) (g : M) : V 0 x g = 2 * Z g - ℓ x := by
  rw [archAbelWeight,zero_mul,abelLowerShear_zero,one_mul,two_mul]

theorem archAbelWeight_regular (d : Lˣ) {x : L} (hx : x ≠ 0) (g : M) :
    V d.val x g = U d x g := by
  let a := Units.mk0 x hx
  change V d.val a.val g = U d a.val g
  rw [abelRegularWeight_eq_boundary,abelBoundaryWeight,abelPlaceLog_infinite]
  change V d.val a.val g = Z g + Z (abelLowerShear (d.val * (a⁻¹).val) * g) - ℓ a.val
  rw [Units.val_inv_eq_inv_val]
  rfl

theorem continuous_archAbelWeight (x : L) (g : M) : Continuous (fun d => V d x g) := by
  have hz : Continuous (Z : M → ℝ) := continuous_abelPlaceHeight F hK hρ v
  exact (continuous_const.add (hz.comp ((continuous_abelLowerShear.comp
    (continuous_id.mul continuous_const)).mul continuous_const))).sub continuous_const

omit [NumberField F] in
private theorem log_product {a x : L} (ha : a ≠ 0) (hx : x ≠ 0) : ℓ (a * x) = ℓ a + ℓ x := by
  rw [jordanLocalLog,jordanLocalLog,jordanLocalLog,norm_mul,mul_pow]
  exact Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr ha)) (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))

theorem archAbelWeight_scale {a x : L} (ha : a ≠ 0) (hx : x ≠ 0) (d : L) (g : M) :
    V (a * d) (a * x) g = V d x g - ℓ a := by
  have he : a * d * (a * x)⁻¹ = d * x⁻¹ := by field_simp
  rw [archAbelWeight,he,log_product F w ha hx,archAbelWeight]
  ring

/-- Uniform logarithmic control on bounded sets of relative differences. -/
theorem exists_archAbelWeight_bound {S : Set M} (hs : IsCompact S) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ S, ∀ d : L, ‖d‖ ≤ R → ∀ x : L, x ≠ 0 → |V d x g| ≤ C + |ℓ x| := by
  obtain ⟨a,ha,ha'⟩ := exists_abelRegularWeight_bound F w hK hρ hs
  have hz : Continuous (Z : M → ℝ) := continuous_abelPlaceHeight F hK hρ v
  obtain ⟨b,hb⟩ := hs.bddAbove_image (show Continuous (fun g : M => |2 * Z g|) from
    (continuous_const.mul hz).abs).continuousOn
  obtain ⟨r,hr⟩ : ∃ r : L, max R 0 < ‖r‖ := by
    let : NontriviallyNormedField L :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    exact NormedField.exists_lt_norm (L) _
  have hr' := (le_max_right R 0).trans_lt hr
  have hr₀ := norm_pos_iff.mp hr'
  have hi := inv_ne_zero hr₀
  refine ⟨a + |b| + 2 * |ℓ r⁻¹|,by positivity,fun g hg d hd x hx => ?_⟩
  by_cases h : d = 0
  · subst d
    rw [archAbelWeight_zero]
    have h₀ : |2 * Z g| ≤ |b| := (hb (mem_image_of_mem _ hg)).trans (le_abs_self b)
    exact (abs_sub _ _).trans (by linarith [abs_nonneg (ℓ r⁻¹)])
  let e₀ := Units.mk0 (r⁻¹ * d) (mul_ne_zero hi h)
  have he : ‖e₀.val‖ ≤ 1 := by
    change ‖r⁻¹ * d‖ ≤ 1
    rw [norm_mul,norm_inv,inv_mul_le_iff₀ hr',mul_one]
    exact hd.trans ((le_max_left _ _).trans hr.le)
  have h₁ := ha' g hg e₀ he (r⁻¹ * x) (mul_ne_zero hi hx)
  rw [← archAbelWeight_regular F w hK hρ e₀ (mul_ne_zero hi hx),log_product F w hi hx] at h₁
  change |V (r⁻¹ * d) (r⁻¹ * x) g| ≤ _ at h₁
  rw [archAbelWeight_scale F w hK hρ hi hx] at h₁
  have h₂ := abs_add_le (V d x g - ℓ r⁻¹) (ℓ r⁻¹)
  rw [sub_add_cancel] at h₂
  linarith [abs_add_le (ℓ r⁻¹) (ℓ x),abs_nonneg b]

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (κ : Measure X) [IsFiniteMeasure κ]
local notation "Y" => A × X
local notation "μ₀" => ρ.prod κ
variable {g : X → Langlands.GeneralLinear 2 (InfiniteCompletion F w)} {f : Adeles F × X → ℂ}

include σ in
omit [CompactSpace X] [T2Space X] in
theorem integrable_archAbelWeight (hg : Continuous g) (d : L)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun p : Y => (V d (P p.1) (g p.2) : ℂ) * f p) (μ₀) := by
  have hz : Continuous (Z : M → ℝ) := continuous_abelPlaceHeight F hK hρ v
  have hG := hg.comp (continuous_snd (X := A))
  by_cases hd : d = 0
  · subst d
    simp_rw [archAbelWeight_zero,Complex.ofReal_sub,sub_mul]
    refine Integrable.sub ?_ (integrable_jordanLogMass F w ρ σ κ hf hc)
    exact ((Complex.continuous_ofReal.comp (continuous_const.mul
      (hz.comp hG))).mul hf).integrable_of_hasCompactSupport hc.mul_left
  let a := Units.mk0 d hd
  have hu : Continuous (fun p : Y => U a (P p.1) (g p.2)) := by
    have hT : Continuous (fun p : Y => splitShear ((a⁻¹).val * P p.1)) :=
      continuous_splitShear.comp (continuous_const.mul ((continuous_infiniteProjection F w).comp continuous_fst))
    exact ((hz.comp hG).add (hz.comp ((continuous_const (y := W)).mul (hT.mul hG)))).sub continuous_const
  refine (((Complex.continuous_ofReal.comp hu).mul hf).integrable_of_hasCompactSupport
    («μ» := (μ₀)) hc.mul_left).congr ?_
  filter_upwards [quasiMeasurePreserving_fst.ae (ae_infiniteProjection_ne_zero F w ρ σ)] with p hp
  exact congrArg (fun r : ℝ => (r : ℂ) * f p) (archAbelWeight_regular F w hK hρ a hp (g p.2)).symm

section Family
variable {T : Type} [TopologicalSpace T] [FirstCountableTopology T]
    {a : T → Adeles F × X → ℂ} {d : T → InfiniteCompletion F w}

omit [FirstCountableTopology T] [SecondCountableTopology X] [BorelSpace X] [MeasurableSpace X] in
private theorem exists_family_majorant (ha : Continuous (Function.uncurry a))
    (hc : HasCompactSupport (Function.uncurry a)) :
    ∃ u : Y → ℂ, Continuous u ∧ HasCompactSupport u ∧ ∀ t p, ‖a t p‖ ≤ ‖u p‖ := by
  obtain ⟨b,hb,_,hbc,_⟩ := exists_continuous_one_zero_of_isCompact
    (hc.isCompact.image continuous_snd) isClosed_empty (by simp)
  obtain ⟨r,hr⟩ := (hc.isCompact_range ha).bddAbove_image continuous_norm.continuousOn
  refine ⟨fun p => (r : ℂ) * b p,continuous_const.mul (Complex.continuous_ofReal.comp b.continuous),
    (hbc.comp_left Complex.ofReal_zero).mul_left,fun t p => ?_⟩
  by_cases he : a t p = 0
  · rw [he,norm_zero]
    exact norm_nonneg _
  have h₁ : b p = 1 := hb (mem_image_of_mem Prod.snd (subset_tsupport (Function.uncurry a)
    (show (t,p) ∈ Function.support (Function.uncurry a) from he)))
  change ‖a t p‖ ≤ ‖(r : ℂ) * b p‖
  rw [h₁,Complex.ofReal_one,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact (hr (mem_image_of_mem _ (mem_range_self (t,p)))).trans (le_abs_self r)

include σ in
/-- A continuous compactly supported family of kernels has a continuous
weighted integral, including at parameters of local scalar type. -/
theorem continuous_archAbelWeight_integral (hg : Continuous g) (hd : Continuous d)
    (ha : Continuous (Function.uncurry a)) (hc : HasCompactSupport (Function.uncurry a)) :
    Continuous (fun t => ∫ p, (V (d t) (P p.1) (g p.2) : ℂ) * a t p ∂(μ₀)) := by
  obtain ⟨r,hr⟩ := hc.isCompact.bddAbove_image (hd.comp continuous_fst).norm.continuousOn
  obtain ⟨C,hC,hm⟩ := exists_archAbelWeight_bound F w hK hρ (isCompact_range hg) r
  obtain ⟨u,hu,huc,hb⟩ := exists_family_majorant F ha hc
  let B₀ : Y → ℝ := fun p => C * ‖u p‖ + ‖(ℓ (P p.1) : ℂ) * u p‖
  have hi : Integrable B₀ (μ₀) := ((hu.integrable_of_hasCompactSupport
    («μ» := (μ₀)) huc).norm.const_mul C).add (integrable_jordanLogMass F w ρ σ κ hu huc).norm
  refine continuous_of_dominated (bound := B₀) (fun t => ?_) (fun t => ?_) hi ?_
  · have ht : Continuous (a t) := ha.comp (continuous_const.prodMk continuous_id)
    have ht' : HasCompactSupport (a t) :=
      HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image continuous_snd)
        (fun p hp => ⟨(t,p),subset_tsupport _ hp,rfl⟩)
    exact (integrable_archAbelWeight F w ρ σ hK hρ κ hg (d t) ht ht').aestronglyMeasurable
  · filter_upwards [quasiMeasurePreserving_fst.ae (ae_infiniteProjection_ne_zero F w ρ σ)] with p hp
    unfold B₀
    by_cases hn : a t p = 0
    · rw [hn,mul_zero,norm_zero]
      positivity
    have hdt : ‖d t‖ ≤ r := hr (mem_image_of_mem _ (subset_tsupport (Function.uncurry a)
      (show (t,p) ∈ Function.support (Function.uncurry a) from hn)))
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,← add_mul]
    exact mul_le_mul (hm _ (mem_range_self p.2) _ hdt _ hp) (hb t p)
      (norm_nonneg _) (add_nonneg hC (abs_nonneg _))
  · refine Eventually.of_forall fun p => ?_
    exact (Complex.continuous_ofReal.comp ((continuous_archAbelWeight F w hK hρ (P p.1)
      (g p.2)).comp hd)).mul (ha.comp (continuous_id.prodMk continuous_const))

end Family
end Langlands.KazhdanPatterson.RankTwoMoments
