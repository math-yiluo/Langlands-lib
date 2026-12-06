import Langlands.Shimura.PEL.HarrisRealLeviNormalization
import Langlands.Shimura.Unitary.KottwitzChartLevelCompactOpenProof

/-! # Compactness of the normalized Harris Levi subgroup -/

noncomputable section

open NumberField Matrix Topology
open Langlands.Algebra.RankOneMatrix
open scoped Classical TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

variable {r : ℕ}

local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "hab" => harrisWitt_indices_ne r
local notation "hr" => Nat.succ_pos r
local notation "Mid" => Middle a b
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "B" => ℝ ⊗[ℚ] A
local notation "Places" => E →+* ℝ
local notation "place" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "τ" => AlgebraInvolution.baseChange σ ℝ
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "H" => HarrisRealGroup (r + 2) Places place
local notation "P" => harrisRealIsotropicLineStabilizer D C hr
local notation "K" => harrisRealNormalizedLevi D C
local notation "e" => D.realMatrixEquiv C
local notation "W" => harrisRealWittEvaluation D C
local notation "π" => harrisRealParabolicProjection D C
local notation "l" => harrisRealLeviRetraction D C

private local instance : TopologicalSpace B := moduleTopology ℝ B
private local instance : IsTopologicalAddGroup B := IsModuleTopology.isTopologicalAddGroup ℝ B
private local instance : Fintype Places := Fintype.ofFinite Places

omit [NumberField E] [IsTotallyReal E] [Algebra E A] [IsScalarTower ℚ E A] in
private theorem actual_t2Space (e' : B ≃ₐ[ℝ] (Places → Mat)) : T2Space B :=
  T2Space.of_injective_continuous e'.injective
    (IsModuleTopology.continuous_of_linearMap e'.toLinearMap)

theorem isClosed_harrisRealNormalizedLevi : IsClosed (K : Set P) := by
  let : T2Space B := actual_t2Space (e)
  let : T2Space G := inferInstanceAs (T2Space (τ).similitudes)
  have hl := isClosed_eq (continuous_harrisRealLeviRetraction D C) continuous_id
  have hs := isClosed_eq (continuous_harrisRealLeviScale D C) (continuous_const (y := 1))
  have hm := isClosed_eq
    (Units.continuous_val.comp (continuous_harrisRealParabolicProjection D C).fst).norm
    (continuous_const (y := 1))
  convert (hl.inter hs).inter hm using 1
  ext p
  change p ∈ K ↔ (l p = p ∧ harrisRealLeviScale D C p = 1) ∧ ‖((π p).1 : ℂ)‖ = 1
  have he (v : ℝˣ) : (v : ℝ) = 1 ↔ v = 1 :=
    ⟨fun h => Units.ext h, fun h => by rw [h, Units.val_one]⟩
  rw [mem_harrisRealNormalizedLevi_iff, ← harrisRealScaleUnit_val, ← harrisRealLineMagnitude_val, he, he]

private theorem multiplier_abs (p : K) : |((p.val : G).val.2 : ℝ)| = 1 := by
  have h := (mem_harrisRealNormalizedLevi_iff D C p.val).mp p.property
  have hs : Real.sqrt |((p.val : G).val.2 : ℝ)| = 1 :=
    congrArg (fun u : ℝˣ => (u : ℝ)) h.1.2
  calc
    _ = (Real.sqrt |((p.val : G).val.2 : ℝ)|) ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
    _ = 1 := by rw [hs, one_pow]

private theorem normalized_middle_unitary (p : K) :
    ((π p.val).2.2.1 : Matrix Mid Mid ℂ) ∈ Matrix.unitaryGroup Mid ℂ := by
  have h := (mem_harrisRealNormalizedLevi_iff D C p.val).mp p.property
  have hu := ((harrisRealCompactLevi D C p.val).2.2.1).property
  change (harrisRealLeviScale D C p.val)⁻¹ • ((π p.val).2.2.1 : Matrix Mid Mid ℂ) ∈
    Matrix.unitaryGroup Mid ℂ at hu
  rwa [← harrisRealScaleUnit_val, h.1.2, Units.val_one, inv_one, one_smul] at hu

private theorem normalized_other_unitary (p : K) (i : Places) (hi : i ≠ place) :
    e ((p.val : G).val.1 : B) i ∈ Matrix.unitaryGroup (Fin (r + 2)) ℂ := by
  have h := (mem_harrisRealNormalizedLevi_iff D C p.val).mp p.property
  have hu := ((harrisRealCompactLevi D C p.val).2.2.2 ⟨i, hi⟩).property
  change (harrisRealLeviScale D C p.val)⁻¹ • (e ((p.val : G).val.1 : B) i) ∈
    Matrix.unitaryGroup (Fin (r + 2)) ℂ at hu
  rwa [← harrisRealScaleUnit_val, h.1.2, Units.val_one, inv_one, one_smul] at hu

private theorem normalized_witt_bound (p : K) (i j : Fin (r + 2)) :
    ‖W ((p.val : G).val.1 : B) i j‖ ≤ 1 := by
  let p' : harrisIsotropicLineStabilizer (d := place) hr :=
    ⟨C.realSimilitudesEquiv D.totallyRealBasis (p.val : G), p.val.property⟩
  let T := harrisWittParabolicMatrix p'
  have h := (mem_harrisRealNormalizedLevi_iff D C p.val).mp p.property
  have hkeep := congrArg (fun u : P => W ((u : G).val.1 : B)) h.1.1
  rw [harrisRealLeviRetraction_value, harrisRealLeviProjection_witt] at hkeep
  change leviMatrixProjection a b T = T at hkeep
  have hfirst : ‖(harrisIsotropicLineCharacter hr p' : ℂ)‖ = 1 :=
    congrArg (fun u : ℝˣ => (u : ℝ)) h.2
  have hlast : ‖T b b‖ = 1 := by
    have he := congrArg (fun z : ℂ => ‖z‖) (harrisWittParabolicMatrix_lastDiagonal p')
    have hν : (p' : H).val.2 = (p.val : G).val.2 :=
      C.realSimilitudesEquiv_multiplier D.totallyRealBasis (p.val : G)
    rw [norm_mul, norm_star, hfirst, one_mul, Complex.norm_real, Real.norm_eq_abs, hν,
      multiplier_abs D C p] at he
    exact he
  change ‖T i j‖ ≤ 1
  by_cases hij : weight a b i = weight a b j
  · by_cases hi : i = a
    · subst i
      have hj : j = a := by
        by_contra hn
        have hle := @weight_le_zero (Fin (r + 2)) _ a b j hn
        rw [weight_left] at hij
        omega
      subst j
      rw [show T a a = _ from harrisWittParabolicMatrix_firstDiagonal p', hfirst]
    · by_cases hib : i = b
      · subst i
        have hj : j = b := by
          by_contra hn
          have hge := @zero_le_weight (Fin (r + 2)) _ a b j hn
          rw [weight_right hab] at hij
          omega
        subst j
        rw [hlast]
      · have hi₀ : weight a b i = 0 := by simp [weight, hi, hib]
        have hja : j ≠ a := by
          intro hj
          rw [hj, hi₀, weight_left] at hij
          omega
        have hjb : j ≠ b := by
          intro hj
          rw [hj, hi₀, weight_right hab] at hij
          omega
        exact entry_norm_bound_of_unitary (normalized_middle_unitary D C p)
          (⟨i, hi, hib⟩ : Mid) (⟨j, hja, hjb⟩ : Mid)
  · have hz := congrFun₂ hkeep i j
    rw [leviMatrixProjection_apply, ite_eq_right hij] at hz
    rw [← hz, norm_zero]
    norm_num

private def matrixBox : Set Mat := (Metric.closedBall (0 : ℂ) 1).matrix

private def placeBox (i : Places) : Set Mat :=
  if i = place then wittConjugation hab '' matrixBox else matrixBox

private def algebraBox : Set B :=
  (e).symm '' Set.pi Set.univ (placeBox D C)

private theorem isCompact_algebraBox : IsCompact (algebraBox D C) := by
  let : IsModuleTopology ℝ (Places → Mat) := isModuleTopologyOfFiniteDimensional
  have he : Continuous (e).symm :=
    IsModuleTopology.continuous_of_linearMap (e).symm.toLinearMap
  have hbox : IsCompact (matrixBox (r := r)) := (isCompact_closedBall (0 : ℂ) 1).matrix
  have hplace (i : Places) : IsCompact (placeBox D C i) := by
    by_cases hi : i = place
    · rw [placeBox, ite_eq_left hi]
      exact hbox.image (wittConjugation hab).toLinearMap.continuous_of_finiteDimensional
    · rwa [placeBox, ite_eq_right hi]
  have hset : Set.pi Set.univ (placeBox D C) = {x | ∀ i, x i ∈ placeBox D C i} := by
    ext x
    exact Set.mem_univ_pi
  rw [algebraBox, hset]
  exact (isCompact_pi_infinite hplace).image he

private theorem unit_mem_algebraBox (p : K) : ((p.val : G).val.1 : B) ∈ algebraBox D C := by
  let U := ((p.val : G).val.1 : B)
  refine ⟨e U, ?_, (e).symm_apply_apply U⟩
  intro i _
  by_cases hi : i = place
  · subst i
    rw [placeBox, ite_eq_left rfl]
    refine ⟨W U, fun j k => mem_closedBall_zero_iff.mpr (normalized_witt_bound D C p j k), ?_⟩
    exact (wittConjugation hab).apply_symm_apply _
  · rw [placeBox, ite_eq_right hi]
    exact fun j k => mem_closedBall_zero_iff.mpr
      (entry_norm_bound_of_unitary (normalized_other_unitary D C p i hi) j k)

private def normalizedEmbedding (p : K) : (B × Bᵐᵒᵖ) × ℝˣ :=
  (Units.embedProduct B (p.val : G).val.1, (p.val : G).val.2)

private theorem isClosedEmbedding_normalizedEmbedding :
    IsClosedEmbedding (normalizedEmbedding D C) := by
  let : Module.Finite ℚ A := D.finite_rat
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing ℝ B
  let : T2Space B := actual_t2Space (e)
  have hG : IsClosedEmbedding (fun g : G => g.val) :=
    .subtypeVal (isClosed_similitudes τ
      (IsModuleTopology.continuous_of_linearMap (τ).linear)
      (IsModuleTopology.continuous_of_linearMap (Algebra.linearMap ℝ B)))
  have hP : IsClosedEmbedding (fun p : P => (p : G)) :=
    .subtypeVal (isClosed_harrisRealIsotropicLineStabilizer D C hr)
  have hK : IsClosedEmbedding (fun p : K => p.val) :=
    .subtypeVal (isClosed_harrisRealNormalizedLevi D C)
  have hB : IsClosedEmbedding (Prod.map (Units.embedProduct (α := B)) (id : ℝˣ → ℝˣ)) :=
    Units.isClosedEmbedding_embedProduct.prodMap .id
  exact hB.comp (hG.comp (hP.comp hK))

private theorem multiplier_mem_signs (p : K) : (p.val : G).val.2 ∈ ({1, -1} : Set ℝˣ) := by
  have ha := multiplier_abs D C p
  by_cases hp : 0 ≤ ((p.val : G).val.2 : ℝ)
  · apply Set.mem_insert_iff.mpr
    left
    apply Units.ext
    rwa [abs_of_nonneg hp] at ha
  · apply Set.mem_insert_of_mem
    apply Set.mem_singleton_iff.mpr
    apply Units.ext
    rw [abs_of_neg (lt_of_not_ge hp)] at ha
    change ((p.val : G).val.2 : ℝ) = -1
    linarith

/-- The block-diagonal Levi subgroup with unit absolute similitude scale and unit
isotropic-line magnitude is compact in its real point topology. -/
def HarrisNormalizedLeviCompactnessStatement : Prop := CompactSpace K

theorem harrisNormalizedLeviCompactness : HarrisNormalizedLeviCompactnessStatement D C := by
  let box := (algebraBox D C).prod (MulOpposite.op '' algebraBox D C)
  let signs : Set ℝˣ := {1, -1}
  have hB := isCompact_algebraBox D C
  have hC : IsCompact (box.prod signs) :=
    (hB.prod (hB.image MulOpposite.continuous_op)).prod (isCompact_singleton.insert _)
  have h := (isClosedEmbedding_normalizedEmbedding D C).isCompact_preimage hC
  have hall : normalizedEmbedding D C ⁻¹' (box.prod signs) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    refine ⟨⟨unit_mem_algebraBox D C p, ?_⟩, multiplier_mem_signs D C p⟩
    exact Set.mem_image_of_mem _ (unit_mem_algebraBox D C p⁻¹)
  exact ⟨hall ▸ h⟩

instance compactSpace_harrisRealNormalizedLevi : CompactSpace K :=
  harrisNormalizedLeviCompactness D C

end Langlands.Shimura.KottwitzReal
