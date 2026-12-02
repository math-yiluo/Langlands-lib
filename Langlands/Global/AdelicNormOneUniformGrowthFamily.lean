import Langlands.Automorphic.GroupSchemeNormOneAtlas
import Langlands.Automorphic.GroupSchemeUniformGrowthFrechetInstances
import Langlands.Automorphic.GroupSchemeSliceAdelicGrowthReduction
import Langlands.Geometry.Manifold.SmoothGroupHomLie
import Langlands.Global.ArthurTruncationRapidDecayReduction
import Langlands.Global.FiniteAdelicGroupCompactOpen

/-! # Restricting uniform-growth families to the norm-one group -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.GroupSchemeFunctions

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.InfiniteAdelicGroupPoints
  Langlands.GroupScheme Langlands.Geometry.Manifold

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {d e : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  (atlas : NormOneLieAtlas F G hsmooth e)

local notation "A" => AdelicGroupPoints F G
local notation "A₁" => normOneSubgroup F G
local notation "H" => InfiniteAdelicGroupPoints F G
local notation "H₁" => infiniteNormOneSubgroup F G
local notation "S" => FinitePlotSmoothRationalFunctions F G
local notation "I₁" => 𝓘(ℝ, Fin e → ℝ)
local notation "I" => 𝓘(ℝ, smoothModel F d)

private theorem evaluate_mul_ofInfinite (f : S) (x : A) (a : H) :
    evaluate F G f.val (x * ofInfinite F G a) =
      evaluate F G f.val (pair F G (infinite F G x * a) (finite F G x)) := by
  congr 1
  calc
    _ = pair F G (infinite F G x) (finite F G x) * ofInfinite F G a := by
      rw [pair_projections]
    _ = _ := by rw [ofInfinite_eq_pair, pair_mul, mul_one]

private theorem normOneInfiniteSlice_eq (f : S) (x : A₁) :
    normOneInfiniteSlice F G (fun y => evaluate F G f.val y.val) x =
      fun a : H₁ => evaluate F G f.val ((x : A) * ofInfinite F G a) := rfl

private theorem contMDiff_normOneSubgroupInclusion :
    letI := atlas.chartedSpace
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    ContMDiff I₁ I ∞ ((H₁).subtype : H₁ → H) := by
  let := atlas.chartedSpace
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  exact atlas.immersion.contMDiff

private theorem contMDiff_evaluate_mul_ofInfinite (f : S) (x : A) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun a : H => evaluate F G f.val (x * ofInfinite F G a)) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let g := finitePlotSmoothSlice F G (finite F G x) f
  have hg := (isPlotSmooth_iff_contMDiff F G hsmooth g.val).mp g.property
  have h := hg.comp (contMDiff_const.mul contMDiff_id :
    ContMDiff I I ∞ (fun a : H => infinite F G x * a))
  simpa only [g, Function.comp_def, Pi.mul_apply, finitePlotSmoothSlice_apply, evaluate_mul_ofInfinite]
    using h

private theorem normOneDirectionalValue_evaluate (f : S) (x : A₁) (j : Fin e) :
    letI := atlas.chartedSpace
    letI := atlas.lieGroup
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    letI := smoothLieGroup F G hsmooth
    groupDirectionalValue I₁ (Pi.single j (1 : ℝ))
        (normOneInfiniteSlice F G (fun y => evaluate F G f.val y.val) x) =
      normOneInfiniteSlice F G (fun y => evaluate F G (finitePlotSmoothDifferentialAction F G hsmooth
        (groupHomTangent I₁ I (H₁).subtype (Pi.single j (1 : ℝ))) f).val y.val) x := by
  let := atlas.chartedSpace
  let := atlas.lieGroup
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let X := groupHomTangent I₁ I (H₁).subtype (Pi.single j (1 : ℝ))
  funext a
  simp only [normOneInfiniteSlice_eq]
  calc
    _ = groupDirectionalValue I X (fun b : H => evaluate F G f.val ((x : A) * ofInfinite F G b))
        ((H₁).subtype a) :=
      groupDirectionalValue_comp_hom I₁ I (H₁).subtype (contMDiff_normOneSubgroupInclusion atlas)
        (Pi.single j (1 : ℝ)) (contMDiff_evaluate_mul_ofInfinite f x) a
    _ = _ := by
      change mvfderiv I (fun b : H => evaluate F G f.val ((x : A) * ofInfinite F G (a.val * b))) 1 X =
        evaluate F G (finitePlotSmoothDifferentialAction F G hsmooth X f).val
          ((x : A) * ofInfinite F G a)
      simp_rw [evaluate_mul_ofInfinite]
      rw [evaluate_finitePlotSmoothDifferentialAction]
      simp only [mul_assoc]

private def ambientEnvelopingOfWord : FreeMonoid (Fin e) →* AdelicEnvelopingAlgebra F G hsmooth := by
  let := atlas.chartedSpace
  let := atlas.lieGroup
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup I (minSmoothness ℝ 3) H := LieGroup.of_le (n := ∞) (by simp)
  exact FreeMonoid.lift fun j =>
    UniversalEnvelopingAlgebra.ι ℂ
      ((1 : ℂ) ⊗ₜ[ℝ] groupHomTangent I₁ I (H₁).subtype (Pi.single j (1 : ℝ)))

variable (hcalc : AdelicDifferentialCommutator F G hsmooth)

private theorem normOneWordDerivative_evaluate (w : FreeMonoid (Fin e)) (f : S) (x : A₁) :
    letI := atlas.chartedSpace
    letI := atlas.lieGroup
    (lieWordDerivative (fun j => Pi.single j (1 : ℝ)) w : (H₁ → ℂ) → H₁ → ℂ)
        (normOneInfiniteSlice F G (fun y => evaluate F G f.val y.val) x) =
      normOneInfiniteSlice F G (fun y => evaluate F G
        (adelicEnvelopingAction F G hsmooth hcalc (ambientEnvelopingOfWord atlas w) f).val y.val) x := by
  let := atlas.chartedSpace
  let := atlas.lieGroup
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup I (minSmoothness ℝ 3) H := LieGroup.of_le (n := ∞) (by simp)
  induction w using FreeMonoid.inductionOn generalizing f with
  | one => simp [Function.End.one_def]
  | of j =>
    simpa only [ambientEnvelopingOfWord, FreeMonoid.lift_eval_of, adelicEnvelopingAction,
      lieWordDerivative, finitePlotSmoothEnvelopingAction_real_generator] using
      normOneDirectionalValue_evaluate atlas f x j
  | mul w v ihw ihv =>
    rw [map_mul, map_mul, map_mul, Module.End.mul_apply]
    change lieWordDerivative _ w (lieWordDerivative _ v _) = _
    rw [ihv, ihw]

private def ambientEnvelopingOfWordSum (D : NormOneDifferentialWord e) :
    AdelicEnvelopingAlgebra F G hsmooth :=
  D.coeff.sum fun w c => c • ambientEnvelopingOfWord atlas w

private theorem normOneDifferential_evaluate (D : NormOneDifferentialWord e) (f : S) (x : A₁) :
    normOneDifferential atlas D (fun y => evaluate F G f.val y.val) x =
      evaluate F G (adelicEnvelopingAction F G hsmooth hcalc (ambientEnvelopingOfWordSum atlas D) f).val x := by
  let ev : S →ₗ[ℂ] ℂ :=
    ⟨⟨fun g => evaluate F G g.val x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  change _ = ev (adelicEnvelopingAction F G hsmooth hcalc (ambientEnvelopingOfWordSum atlas D) f)
  simp only [normOneDifferential, lieWordAction, ambientEnvelopingOfWordSum, Finsupp.sum,
    Finset.sum_apply, Pi.smul_apply, normOneWordDerivative_evaluate atlas hcalc, normOneInfiniteSlice,
    map_one, mul_one, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, ev]
  rfl

section CompactFamilies

variable [LocallyOfFiniteType G.X.hom]
  {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hClosed : IsClosedSubgroup rho)
  (R : ℝ) (L : Subgroup (FiniteAdelicGroupPoints F G))

local notation "V" => UniformGrowthFrechetSpace F G rho hsmooth hcalc hN hClosed R L
local notation "value" => UniformGrowthFrechetSpace.toFun F G rho hsmooth hcalc hN hClosed R L
local notation "height" => RepresentationGrowth.adelicSourceNorm F G rho

/-- A compact subset of one fixed-level uniform-growth space gives a common
finite level and uniform norm-one derivative bounds after restriction. -/
def CompactGrowthFamilyNormOneStatement (C : Set V) : Prop :=
  have := ‹LocallyOfFiniteType G.X.hom›;
  IsOpen (L : Set (FiniteAdelicGroupPoints F G)) → IsCompact C →
  (∃ (K₀ : Subgroup (FiniteAdelicGroupPoints F G)) (hc : IsCompact (K₀ : Set (FiniteAdelicGroupPoints F G))),
    IsOpen (K₀ : Set (FiniteAdelicGroupPoints F G)) ∧
      ∀ f ∈ C, IsNormOneCr atlas ∞ K₀ hc (fun x => value f x)) ∧
  ∃ p : ℝ, 0 ≤ p ∧ ∀ D : NormOneDifferentialWord e, ∃ B : ℝ, 0 ≤ B ∧
    ∀ f ∈ C, ∀ x : A₁, ‖normOneDifferential atlas D (fun y => value f y) x‖ ≤ B * height x ^ p

set_option maxHeartbeats 800000 in
/-- Use the immersion to restrict the smooth slices. Compactness bounds the
norm of each ambient weighted derivative, which gives the norm-one bound
by the chain rule for invariant derivatives. -/
theorem compactGrowthFamilyNormOne (C : Set V) :
    CompactGrowthFamilyNormOneStatement atlas hcalc rho hN hClosed R L C := by
  intro hL hC
  let raw (f : V) : S := (f : uniformGrowthLevelSubmodule F G rho hsmooth hcalc R L).val
  refine ⟨?_, ?_⟩
  · obtain ⟨K, hK⟩ := FiniteAdelicGroupPoints.exists_isCompact_openSubgroup F G
    let K₀ := K.toSubgroup ⊓ L
    have hK₀c : IsCompact (K₀ : Set (FiniteAdelicGroupPoints F G)) :=
      hK.inter_right (L.isClosed_of_isOpen hL)
    have hK₀o : IsOpen (K₀ : Set (FiniteAdelicGroupPoints F G)) := K.isOpen.inter hL
    refine ⟨K₀, hK₀c, hK₀o, fun f _ => ⟨?_, ?_, ?_⟩⟩
    · intro gamma x
      obtain ⟨q, hq⟩ := gamma.property
      have hval : rational F G q = (gamma.val : A) := congrArg Subtype.val hq
      change evaluate F G (raw f).val (gamma.val.val * x.val) = evaluate F G (raw f).val x.val
      rw [← hval, evaluate_rational_mul]
    · intro k x
      exact congrArg (fun a : S => evaluate F G a.val x.val)
        ((f : uniformGrowthLevelSubmodule F G rho hsmooth hcalc R L).property.1 k.val k.property.2)
    · intro x
      let := atlas.chartedSpace
      let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
      let := smoothChartedSpace F G hsmooth
      change ContMDiff I₁ 𝓘(ℝ, ℂ) ∞
        (normOneInfiniteSlice F G (fun y => evaluate F G (raw f).val y.val) x)
      rw [normOneInfiniteSlice_eq]
      exact (contMDiff_evaluate_mul_ofInfinite (raw f) x).comp (contMDiff_normOneSubgroupInclusion atlas)
  · obtain ⟨c₀, hc₀, hc₀le⟩ :=
      ArthurTruncation.exists_pos_le_adelicSourceNorm (F := F) (G := G) rho hN
    let p := max R 0
    have hRp : R - p ≤ 0 := sub_nonpos.mpr (le_max_left _ _)
    refine ⟨p, le_max_right _ _, fun D => ?_⟩
    let W := weightedDerivativeCLM F G rho hsmooth hcalc hN hClosed R L
      (ambientEnvelopingOfWordSum atlas D)
    obtain ⟨B, hB⟩ := (hC.image W.continuous.norm).bddAbove
    let B₀ := max B 0
    have hB₀ : 0 ≤ B₀ := le_max_right _ _
    refine ⟨B₀ * c₀ ^ (R - p), mul_nonneg hB₀ (Real.rpow_nonneg hc₀.le _), fun f hf x => ?_⟩
    have hxpos : 0 < height x := hc₀.trans_le (hc₀le x)
    have hwpos : 0 < height x ^ R := Real.rpow_pos_of_pos hxpos _
    have hb : ‖W f‖ ≤ B₀ := (hB ⟨f, hf, rfl⟩).trans (le_max_left _ _)
    have he := (lp.norm_apply_le_norm ENNReal.top_ne_zero (W f) x.val).trans hb
    simp only [W, weightedDerivativeCLM_apply, weightedDerivative_apply, ← div_eq_mul_inv, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwpos] at he
    calc
      _ = ‖evaluate F G (adelicEnvelopingAction F G hsmooth hcalc
          (ambientEnvelopingOfWordSum atlas D) (raw f)).val x‖ :=
        congrArg norm (normOneDifferential_evaluate atlas hcalc D (raw f) x)
      _ ≤ B₀ * height x ^ R := (div_le_iff₀ hwpos).mp (by simpa only [raw] using he)
      _ = B₀ * height x ^ (R - p) * height x ^ p := by
        rw [mul_assoc, ← Real.rpow_add hxpos, sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hc₀ (hc₀le x) hRp) hB₀) (Real.rpow_nonneg hxpos.le _)

omit [LocallyOfFiniteType G.X.hom] in
/-- Each norm-one differential operator is dominated by one ambient weighted derivative: for
every linear combination `D` of norm-one words there is an element `a` of the adelic enveloping
algebra such that, for every `f` of the fixed-level uniform-growth space, the norm-one derivative
`D f` at `x` is at most the supremum norm of the weighted derivative `(a f) ‖·‖^{-R}` times
`‖x‖^R`. -/
theorem exists_norm_normOneDifferential_le_weightedDerivative (D : NormOneDifferentialWord e) :
    ∃ a : AdelicEnvelopingAlgebra F G hsmooth, ∀ (f : V) (x : A₁),
      ‖normOneDifferential atlas D (fun y => value f y) x‖ ≤
        ‖weightedDerivativeCLM F G rho hsmooth hcalc hN hClosed R L a f‖ * height x ^ R := by
  refine ⟨ambientEnvelopingOfWordSum atlas D, fun f x => ?_⟩
  obtain ⟨c₀, hc₀, hc₀le⟩ :=
    ArthurTruncation.exists_pos_le_adelicSourceNorm (F := F) (G := G) rho hN
  let raw : S := (f : uniformGrowthLevelSubmodule F G rho hsmooth hcalc R L).val
  let W := weightedDerivativeCLM F G rho hsmooth hcalc hN hClosed R L
    (ambientEnvelopingOfWordSum atlas D)
  have hxpos : 0 < height x := hc₀.trans_le (hc₀le x)
  have hwpos : 0 < height x ^ R := Real.rpow_pos_of_pos hxpos _
  have he := lp.norm_apply_le_norm ENNReal.top_ne_zero (W f) x.val
  simp only [W, weightedDerivativeCLM_apply, weightedDerivative_apply, ← div_eq_mul_inv, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwpos] at he
  calc
    _ = ‖evaluate F G (adelicEnvelopingAction F G hsmooth hcalc
        (ambientEnvelopingOfWordSum atlas D) raw).val x‖ :=
      congrArg norm (normOneDifferential_evaluate atlas hcalc D raw x)
    _ ≤ _ := (div_le_iff₀ hwpos).mp (by simpa only [raw, W, weightedDerivativeCLM_apply] using he)

end CompactFamilies

end Langlands.Automorphic.GroupSchemeFunctions
