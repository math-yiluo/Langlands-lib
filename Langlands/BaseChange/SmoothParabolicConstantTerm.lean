import Langlands.BaseChange.ContinuousParabolicConstantTerm
import Langlands.BaseChange.ArchimedeanRadicalDiscriminant
import Langlands.Representation.Archimedean.PrincipalSeriesStability
import Langlands.Analysis.CompactLinearParameterIntegralProof
import Langlands.Analysis.SmoothLinearDeterminant

/-! # Smoothness and positivity of archimedean parabolic constant terms -/

noncomputable section

open MeasureTheory Topology
open scoped CompactlySupported ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.BaseChange

open Langlands.GeneralLinear Langlands.BaseChange.TwistedLocalDescent

-- The operator norm and the product topology on matrices agree definitionally, but
-- resolving the charts on units needs reduction through the normed-ring instances.
set_option backward.isDefEq.respectTransparency false

universe u

variable {F : Type u} [RCLike F] {n : ℕ} (B : BlockShape n)

/-- Tuples of square matrices of the block sizes of `B`. -/
abbrev LeviBlocks (B : BlockShape n) (F : Type u) :=
  ∀ i : Fin B.length, Matrix (Fin (B.size i)) (Fin (B.size i)) F

set_option hygiene false in
local notation "G" => GeneralLinear n F
set_option hygiene false in
local notation "M" => B.Levi F
set_option hygiene false in
local notation "U" => B.unipotentRadical F
set_option hygiene false in
local notation "V" => LeviBlocks B F

section Extension

open Classical in
/-- The extension by zero of a function on the Levi subgroup to all tuples of
block matrices. -/
def leviExtension (h : M → ℂ) (X : V) : ℂ :=
  if hX : ∀ i, IsUnit (X i) then h (fun i => (hX i).unit) else 0

theorem leviExtension_val (h : M → ℂ) (m : M) :
    leviExtension B h (fun i => ((m i : GeneralLinear (B.size i) F) :
      Matrix (Fin (B.size i)) (Fin (B.size i)) F)) = h m := by
  have hX : ∀ i, IsUnit ((m i : GeneralLinear (B.size i) F) :
      Matrix (Fin (B.size i)) (Fin (B.size i)) F) := fun i => (m i).isUnit
  unfold leviExtension
  split_ifs with h
  · congr 1
    funext i
    exact Units.ext rfl
  · exact absurd hX h

/-- The open set of tuples of invertible blocks. -/
def leviUnitTuples : Set V := {X | ∀ i, IsUnit (X i)}

theorem isOpen_leviUnitTuples : IsOpen (leviUnitTuples (F := F) B) := by
  have h : leviUnitTuples B =
      ⋂ i, (fun X : V => X i) ⁻¹' {Y : Matrix (Fin (B.size i)) (Fin (B.size i)) F | IsUnit Y} := by
    ext X
    simp [leviUnitTuples]
  rw [h]
  exact isOpen_iInter_of_finite fun i => Units.isOpen.preimage (continuous_apply i)

theorem exists_eq_of_mem_leviUnitTuples {X : V} (hX : X ∈ leviUnitTuples B) :
    ∃ m : M, X = fun i => ((m i : GeneralLinear (B.size i) F) :
      Matrix (Fin (B.size i)) (Fin (B.size i)) F) :=
  ⟨fun i => (hX i).unit, funext fun i => (IsUnit.unit_spec (hX i)).symm⟩

/-- The block-diagonal matrix of a tuple of blocks, in the standard coordinates. -/
def blockDiagonalLinear : V →ₗ[ℝ] Matrix (Fin n) (Fin n) F where
  toFun X := Matrix.reindex B.indexEquiv B.indexEquiv (Matrix.blockDiagonal' X)
  map_add' X Y := by
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply,
      Matrix.blockDiagonal'_add]
  map_smul' c X := by
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply,
      RingHom.id_apply, Matrix.blockDiagonal'_apply]
    split_ifs <;> simp

/-- The block-diagonal embedding as a continuous real-linear map. -/
def blockDiagonalCLM : V →L[ℝ] Matrix (Fin n) (Fin n) F :=
  LinearMap.toContinuousLinearMap (blockDiagonalLinear B)

theorem blockDiagonalCLM_leviEmbedding (m : M) :
    blockDiagonalCLM B (fun i => ((m i : GeneralLinear (B.size i) F) :
      Matrix (Fin (B.size i)) (Fin (B.size i)) F)) =
      ((B.leviEmbedding F m : G) : Matrix (Fin n) (Fin n) F) := rfl

end Extension

section ConstantTerm

variable (K : Subgroup G) [CompactSpace K]

/-- The radical and compact coordinates at which some conjugate of a Levi
translate meets the support of `f`. -/
def radicalSupport (f : C_c(G, ℂ)) : Set (U × K) :=
  (Prod.snd '' ((fun p : M × U => B.leviEmbedding F p.1 * ((p.2 : B.parabolic F) : G)) ⁻¹'
    ((fun p : K × G => (p.1 : G) * p.2 * (p.1 : G)⁻¹) '' (Set.univ ×ˢ tsupport f)))) ×ˢ
    Set.univ

theorem isCompact_radicalSupport (f : C_c(G, ℂ)) : IsCompact (radicalSupport B K f) := by
  let j : M × U → G := fun p => B.leviEmbedding F p.1 * ((p.2 : B.parabolic F) : G)
  have hj : IsClosedEmbedding j := ParabolicConstantTerm.isClosedEmbedding_leviRadical B
  let conj : K × G → G := fun p => (p.1 : G) * p.2 * (p.1 : G)⁻¹
  have hconj : Continuous conj :=
    ((continuous_subtype_val.comp continuous_fst).mul continuous_snd).mul
      (continuous_subtype_val.comp continuous_fst).inv
  have hS : IsCompact (j ⁻¹' (conj '' (Set.univ ×ˢ tsupport f))) := hj.isCompact_preimage
    ((isCompact_univ.prod f.hasCompactSupport).image hconj)
  exact (hS.image continuous_snd).prod isCompact_univ

omit [CompactSpace K] in
theorem constantTermIntegrand_eq_zero (f : C_c(G, ℂ)) (m : M) (p : U × K)
    (hp : p ∉ radicalSupport B K f) :
    f ((p.2 : G)⁻¹ * (B.leviEmbedding F m * ((p.1 : B.parabolic F) : G)) * (p.2 : G)) = 0 := by
  by_contra hne
  apply hp
  refine ⟨⟨(m, p.1), ⟨(p.2, _), ⟨Set.mem_univ _, subset_tsupport _ hne⟩, ?_⟩, rfl⟩,
    Set.mem_univ _⟩
  change (p.2 : G) * ((p.2 : G)⁻¹ * (B.leviEmbedding F m * ((p.1 : B.parabolic F) : G)) *
    (p.2 : G)) * (p.2 : G)⁻¹ = B.leviEmbedding F m * ((p.1 : B.parabolic F) : G)
  group

omit [CompactSpace K] in
theorem continuous_constantTermIntegrand (f : C_c(G, ℂ)) (m : M) :
    Continuous fun p : U × K =>
      f ((p.2 : G)⁻¹ * (B.leviEmbedding F m * ((p.1 : B.parabolic F) : G)) * (p.2 : G)) := by
  have hk : Continuous fun p : U × K => (p.2 : G) :=
    continuous_subtype_val.comp continuous_snd
  have hu : Continuous fun p : U × K => ((p.1 : B.parabolic F) : G) :=
    (continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst
  exact f.continuous.comp ((hk.inv.mul (continuous_const.mul hu)).mul hk)

theorem hasCompactSupport_constantTermIntegrand (f : C_c(G, ℂ)) (m : M) :
    HasCompactSupport fun p : U × K =>
      f ((p.2 : G)⁻¹ * (B.leviEmbedding F m * ((p.1 : B.parabolic F) : G)) * (p.2 : G)) :=
  HasCompactSupport.intro (isCompact_radicalSupport B K f)
    fun p hp => constantTermIntegrand_eq_zero B K f m p hp

variable [MeasurableSpace (U × K)] [BorelSpace (U × K)]
  (μ : Measure (U × K)) [IsFiniteMeasureOnCompacts μ]

/-- The parabolic constant term of a smooth test, normalized by a weight that is
smooth on the invertible block tuples, is smooth on the invertible block tuples. -/
theorem contDiffOn_leviExtension_continuousParabolicConstantTerm
    (weight : C(M, ℂ)) (hw : ContDiffOn ℝ ∞ (leviExtension B weight) (leviUnitTuples B))
    (f : C_c(G, ℂ)) (hf : ContMDiff (Archimedean.matrixModel F n) 𝓘(ℝ, ℂ) ∞ f) :
    ContDiffOn ℝ ∞ (leviExtension B (continuousParabolicConstantTerm B K μ weight f))
      (leviUnitTuples B) := by
  let a : U × K → Matrix (Fin n) (Fin n) F := fun p => (((p.2 : G)⁻¹ : G) : Matrix _ _ F)
  let b : U × K → Matrix (Fin n) (Fin n) F := fun p =>
    (((p.1 : B.parabolic F) : G) : Matrix _ _ F) * ((p.2 : G) : Matrix _ _ F)
  have hk : Continuous fun p : U × K => (p.2 : G) :=
    continuous_subtype_val.comp continuous_snd
  have hu : Continuous fun p : U × K => ((p.1 : B.parabolic F) : G) :=
    (continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst
  have ha : Continuous a := Units.continuous_val.comp hk.inv
  have hb : Continuous b := (Units.continuous_val.comp hu).mul (Units.continuous_val.comp hk)
  let A : U × K → V →L[ℝ] Matrix (Fin n) (Fin n) F := fun p =>
    (ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) F) (a p) (b p)).comp
      (blockDiagonalCLM B)
  have hA : Continuous A :=
    (((ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) F)).continuous.comp
      ha).clm_apply hb).clm_comp continuous_const
  have hAm (p : U × K) (m : M) :
      A p (fun i => ((m i : GeneralLinear (B.size i) F) :
        Matrix (Fin (B.size i)) (Fin (B.size i)) F)) =
        (((p.2 : G)⁻¹ * (B.leviEmbedding F m * ((p.1 : B.parabolic F) : G)) * (p.2 : G) : G) :
          Matrix (Fin n) (Fin n) F) := by
    simp only [A, a, b, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mulLeftRight_apply, blockDiagonalCLM_leviEmbedding, Units.val_mul,
      mul_assoc]
  have hφ := Archimedean.contDiffOn_unitsExtension hf
  have hAt : ∀ y ∈ radicalSupport B K f, ∀ X ∈ leviUnitTuples B,
      A y X ∈ {Y : Matrix (Fin n) (Fin n) F | IsUnit Y} := by
    intro y _ X hX
    obtain ⟨m, rfl⟩ := exists_eq_of_mem_leviUnitTuples B hX
    rw [hAm]
    exact Units.isUnit _
  obtain ⟨hJ, -⟩ := Langlands.Analysis.compactLinearParameterIntegral (U × K) V
    (Matrix (Fin n) (Fin n) F) μ (radicalSupport B K f) (isCompact_radicalSupport B K f)
    (leviUnitTuples B) (isOpen_leviUnitTuples B) {Y | IsUnit Y} Units.isOpen
    (fun _ => (1 : ℂ)) continuous_const A hA (Archimedean.unitsExtension f) hφ hAt
  refine (hw.mul hJ).congr ?_
  intro X hX
  obtain ⟨m, rfl⟩ := exists_eq_of_mem_leviUnitTuples B hX
  rw [leviExtension_val, leviExtension_val, continuousParabolicConstantTerm_apply]
  congr 1
  have hpt (p : U × K) : (1 : ℂ) * Archimedean.unitsExtension f (A p (fun i =>
      ((m i : GeneralLinear (B.size i) F) : Matrix (Fin (B.size i)) (Fin (B.size i)) F))) =
      f ((p.2 : G)⁻¹ * (B.leviEmbedding F m * ((p.1 : B.parabolic F) : G)) * (p.2 : G)) := by
    rw [one_mul, hAm, Archimedean.unitsExtension_val]
  simp_rw [hpt]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    fun p hp => constantTermIntegrand_eq_zero B K f m p hp).symm

/-- A nonnegative test has a nonnegative constant term for a nonnegative weight. -/
theorem continuousParabolicConstantTerm_nonneg
    (weight : C(M, ℂ)) (hw : ∀ m, 0 ≤ (weight m).re ∧ (weight m).im = 0)
    (f : C_c(G, ℂ)) (hf : ∀ g, 0 ≤ (f g).re ∧ (f g).im = 0) (m : M) :
    0 ≤ (continuousParabolicConstantTerm B K μ weight f m).re ∧
      (continuousParabolicConstantTerm B K μ weight f m).im = 0 := by
  have hint := (continuous_constantTermIntegrand B K f m).integrable_of_hasCompactSupport
    (μ := μ) (hasCompactSupport_constantTermIntegrand B K f m)
  have hre := integral_re hint
  have him := integral_im hint
  simp only [RCLike.re_to_complex, RCLike.im_to_complex] at hre him
  rw [continuousParabolicConstantTerm_apply, Complex.mul_re, Complex.mul_im, (hw m).2,
    ← hre, ← him]
  have him0 : (∫ p : U × K, (f ((p.2 : G)⁻¹ *
      (B.leviEmbedding F m * ((p.1 : B.parabolic F) : G)) * (p.2 : G))).im ∂μ) = 0 := by
    simp only [(hf _).2, integral_zero]
  rw [him0]
  refine ⟨?_, by ring⟩
  simp only [zero_mul, sub_zero]
  exact mul_nonneg (hw m).1 (integral_nonneg fun p => (hf _).1)

/-- A nonnegative test that is positive at a Levi element has a constant term
with positive real part there, when the weight is positive there and the
measure charges open sets. -/
theorem continuousParabolicConstantTerm_re_pos [μ.IsOpenPosMeasure]
    (weight : C(M, ℂ)) (f : C_c(G, ℂ)) (hf : ∀ g, 0 ≤ (f g).re ∧ (f g).im = 0) (m : M)
    (hwm : 0 < (weight m).re) (hwm' : (weight m).im = 0)
    (hfm : 0 < (f (B.leviEmbedding F m)).re) :
    0 < (continuousParabolicConstantTerm B K μ weight f m).re := by
  have hint := (continuous_constantTermIntegrand B K f m).integrable_of_hasCompactSupport
    (μ := μ) (hasCompactSupport_constantTermIntegrand B K f m)
  have hre := integral_re hint
  simp only [RCLike.re_to_complex] at hre
  rw [continuousParabolicConstantTerm_apply, Complex.mul_re, hwm', zero_mul, sub_zero, ← hre]
  refine mul_pos hwm ?_
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (1 : U × K))
    (Complex.continuous_re.comp (continuous_constantTermIntegrand B K f m))
    ((hasCompactSupport_constantTermIntegrand B K f m).comp_left Complex.zero_re)
    (fun p => (hf _).1) ?_
  change (f (((1 : K) : G)⁻¹ * (B.leviEmbedding F m * (((1 : U) : B.parabolic F) : G)) *
    ((1 : K) : G))).re ≠ 0
  simp only [OneMemClass.coe_one, inv_one, one_mul, mul_one]
  exact hfm.ne'

end ConstantTerm

section HalfModulus

private theorem contDiff_entry {k : ℕ} (p q : Fin k) :
    ContDiff ℝ ∞ (fun y : Matrix (Fin k) (Fin k) F => y p q) := by
  let L : Matrix (Fin k) (Fin k) F →ₗ[ℝ] F :=
    { toFun := fun y => y p q, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (LinearMap.toContinuousLinearMap L).contDiff

private theorem contDiff_matrixDet {k : ℕ} :
    ContDiff ℝ ∞ (fun y : Matrix (Fin k) (Fin k) F => y.det) := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => contDiff_entry _ _)

private theorem contDiff_algebraNorm : ContDiff ℝ ∞ (fun z : F => Algebra.norm ℝ z) := by
  have h : (fun z : F => Algebra.norm ℝ z) =
      (fun A : F →L[ℝ] F => A.det) ∘ ContinuousLinearMap.mul ℝ F := by
    funext z
    rw [Algebra.norm_apply, Function.comp_apply]
    congr 1
  rw [h]
  exact Langlands.Analysis.contDiff_continuousLinearMap_det.comp
    (ContinuousLinearMap.mul ℝ F).contDiff

/-- The determinant of the adjoint action on the lower radical, in block coordinates. -/
private def lowerAdjointDet (X : V) : F :=
  ∏ ik ∈ Finset.univ.filter (fun ik : Fin B.length × Fin B.length => ik.2 < ik.1),
    (X ik.1).det ^ B.size ik.2 * (Ring.inverse (X ik.2)).det ^ B.size ik.1

private theorem lowerAdjointDet_val (m : M) :
    lowerAdjointDet B (fun i => ((m i : GeneralLinear (B.size i) F) :
      Matrix (Fin (B.size i)) (Fin (B.size i)) F)) = (lowerAdjoint B m).det := by
  rw [det_lowerAdjoint, lowerAdjointDet]
  refine Finset.prod_congr rfl fun ik _ => ?_
  rw [Ring.inverse_unit]

private theorem contDiffAt_lowerAdjointDet {X : V} (hX : X ∈ leviUnitTuples B) :
    ContDiffAt ℝ ∞ (lowerAdjointDet B) X := by
  unfold lowerAdjointDet
  refine contDiffAt_prod fun ik _ => ?_
  refine ContDiffAt.mul (ContDiffAt.pow ?_ _) (ContDiffAt.pow ?_ _)
  · exact (contDiff_matrixDet.comp (contDiff_pi.mp contDiff_id ik.1)).contDiffAt
  · have hinv : ContDiffAt ℝ ∞ Ring.inverse (X ik.2) := by
      have h := contDiffAt_ringInverse ℝ (n := ∞) (hX ik.2).unit
      rwa [IsUnit.unit_spec] at h
    exact contDiff_matrixDet.contDiffAt.comp X (hinv.comp X
      (contDiff_pi.mp contDiff_id ik.2).contDiffAt)

/-- The archimedean half modulus of the Levi is smooth on the invertible block tuples. -/
theorem contDiffOn_leviExtension_halfModulus :
    ContDiffOn ℝ ∞ (leviExtension B fun m : M => (archimedeanLeviHalfModulus B m : ℂ))
      (leviUnitTuples B) := by
  have hsmooth : ContDiffOn ℝ ∞ (fun X : V =>
      ((Real.sqrt (|Algebra.norm ℝ (lowerAdjointDet B X)|⁻¹) : ℝ) : ℂ)) (leviUnitTuples B) := by
    intro X hX
    obtain ⟨m, rfl⟩ := exists_eq_of_mem_leviUnitTuples B hX
    have hpos := archimedeanLeviHalfModulus_pos B m
    rw [archimedeanLeviHalfModulus, ← lowerAdjointDet_val] at hpos
    have h1 : 0 < |Algebra.norm ℝ (lowerAdjointDet B _)|⁻¹ := Real.sqrt_pos.mp hpos
    have h2 : 0 < |Algebra.norm ℝ (lowerAdjointDet B _)| := inv_pos.mp h1
    have h3 : Algebra.norm ℝ (lowerAdjointDet B _) ≠ 0 := abs_pos.mp h2
    let X₀ : V := fun i => ((m i : GeneralLinear (B.size i) F) :
      Matrix (Fin (B.size i)) (Fin (B.size i)) F)
    have hN : ContDiffAt ℝ ∞ (fun X => Algebra.norm ℝ (lowerAdjointDet B X)) X₀ :=
      contDiff_algebraNorm.contDiffAt.comp X₀ (contDiffAt_lowerAdjointDet B hX)
    have hA : ContDiffAt ℝ ∞ ((fun x : ℝ => |x|) ∘
        fun X => Algebra.norm ℝ (lowerAdjointDet B X)) X₀ :=
      (contDiffAt_abs h3).comp X₀ hN
    have hI : ContDiffAt ℝ ∞ ((fun x : ℝ => x⁻¹) ∘ (fun x : ℝ => |x|) ∘
        fun X => Algebra.norm ℝ (lowerAdjointDet B X)) X₀ :=
      (contDiffAt_inv ℝ h2.ne').comp X₀ hA
    have hS : ContDiffAt ℝ ∞ ((fun x : ℝ => Real.sqrt x) ∘ (fun x : ℝ => x⁻¹) ∘
        (fun x : ℝ => |x|) ∘ fun X => Algebra.norm ℝ (lowerAdjointDet B X)) X₀ :=
      (Real.contDiffAt_sqrt h1.ne').comp X₀ hI
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp X₀ hS).contDiffWithinAt
  refine hsmooth.congr ?_
  intro X hX
  obtain ⟨m, rfl⟩ := exists_eq_of_mem_leviUnitTuples B hX
  rw [leviExtension_val, archimedeanLeviHalfModulus, lowerAdjointDet_val]

end HalfModulus

/-- Over `ℝ` or `ℂ`, the parabolic constant term of a smooth compactly supported
test, with a weight that is smooth on the invertible block tuples, is smooth on
the invertible block tuples; for a nonnegative weight and test it is
nonnegative, and it has positive real part at a Levi element where the weight
and the test are positive, when the measure charges open sets. -/
def SmoothParabolicConstantTermStatement : Prop :=
  ∀ (F : Type u) [RCLike F] (n : ℕ) (B : BlockShape n) (K : Subgroup (GeneralLinear n F))
    [CompactSpace K] [MeasurableSpace (B.unipotentRadical F × K)]
    [BorelSpace (B.unipotentRadical F × K)] (μ : Measure (B.unipotentRadical F × K))
    [IsFiniteMeasureOnCompacts μ] (weight : C(B.Levi F, ℂ)) (f : C_c(GeneralLinear n F, ℂ)),
    (ContDiffOn ℝ ∞ (leviExtension B weight) (leviUnitTuples B) →
      ContMDiff (Archimedean.matrixModel F n) 𝓘(ℝ, ℂ) ∞ f →
      ContDiffOn ℝ ∞ (leviExtension B (continuousParabolicConstantTerm B K μ weight f))
        (leviUnitTuples B)) ∧
    ((∀ m, 0 ≤ (weight m).re ∧ (weight m).im = 0) → (∀ g, 0 ≤ (f g).re ∧ (f g).im = 0) →
      ∀ m, 0 ≤ (continuousParabolicConstantTerm B K μ weight f m).re ∧
        (continuousParabolicConstantTerm B K μ weight f m).im = 0) ∧
    (μ.IsOpenPosMeasure → (∀ g, 0 ≤ (f g).re ∧ (f g).im = 0) → ∀ m,
      0 < (weight m).re → (weight m).im = 0 → 0 < (f (B.leviEmbedding F m)).re →
      0 < (continuousParabolicConstantTerm B K μ weight f m).re)

theorem smoothParabolicConstantTerm : SmoothParabolicConstantTermStatement.{u} := by
  intro F _ n B K _ _ _ μ _ weight f
  exact ⟨fun hw hf => contDiffOn_leviExtension_continuousParabolicConstantTerm B K μ weight hw f hf,
    fun hw hf m => continuousParabolicConstantTerm_nonneg B K μ weight hw f hf m,
    fun _ hf m hwm hwm' hfm => continuousParabolicConstantTerm_re_pos B K μ weight f hf m hwm hwm' hfm⟩

end Langlands.BaseChange
