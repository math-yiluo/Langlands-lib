import Langlands.Automorphic.GroupSchemeNormOneAtlas
import Langlands.Automorphic.GroupSchemeUniformGrowthFrechetInstances
import Langlands.Automorphic.GroupSchemeSliceAdelicGrowthReduction
import Langlands.Geometry.Manifold.SmoothGroupHomLie
import Langlands.Global.ArthurTruncationRapidDecayReduction
import Langlands.Global.FiniteAdelicGroupCompactOpen

/-! # Norm-one differentials as restricted ambient enveloping differentials

Every norm-one invariant differential operator, applied to the restriction of a smooth
function on `G(𝔸)` to the norm-one subgroup, is the restriction of one ambient adelic
enveloping-algebra differential applied to that function. Restrictions of smooth
rational-invariant functions of a compact finite level are smooth in the norm-one atlas
with the same level.
-/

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

/-- **A norm-one differential is a restricted ambient differential.** For every linear
combination `D` of norm-one invariant words there is one element `a` of the adelic enveloping
algebra with `‖(D f)(x)‖ = ‖(a f)(x)‖` for every smooth rational-invariant `f` and every
norm-one point `x`. -/
theorem exists_normOneDifferential_eq_envelopingRestriction (D : NormOneDifferentialWord e) :
    ∃ a : AdelicEnvelopingAlgebra F G hsmooth, ∀ (f : S) (x : A₁),
      ‖normOneDifferential atlas D (fun y => evaluate F G f.val y.val) x‖ =
        ‖evaluate F G (adelicEnvelopingAction F G hsmooth hcalc a f).val x.val‖ :=
  ⟨ambientEnvelopingOfWordSum atlas D,
    fun f x => congrArg norm (normOneDifferential_evaluate atlas hcalc D f x)⟩

/-- **Restriction keeps the finite level.** The restriction to the norm-one subgroup of a
smooth function on `G(F)\G(𝔸)` that is right invariant under a compact subgroup `L` of
`G(𝔸_f)` is invariant under the rational norm-one points, right invariant under `L`, and
smooth in the norm-one atlas. -/
theorem isNormOneCr_evaluate_of_level (f : S)
    {L : Subgroup (FiniteAdelicGroupPoints F G)}
    (hL : IsCompact (L : Set (FiniteAdelicGroupPoints F G)))
    (hf : f.val ∈ levelSubmodule F G L) :
    IsNormOneCr atlas ∞ L hL (fun x => evaluate F G f.val x.val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro gamma x
    obtain ⟨q, hq⟩ := gamma.property
    have hval : rational F G q = (gamma.val : A) := congrArg Subtype.val hq
    change evaluate F G f.val (gamma.val.val * x.val) = evaluate F G f.val x.val
    rw [← hval, evaluate_rational_mul]
  · intro k x
    exact congrArg (fun a : ContinuousRationalFunctions F G => evaluate F G a x.val) (hf k)
  · intro x
    let := atlas.chartedSpace
    let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    let := smoothChartedSpace F G hsmooth
    change ContMDiff I₁ 𝓘(ℝ, ℂ) ∞
      (normOneInfiniteSlice F G (fun y => evaluate F G f.val y.val) x)
    rw [normOneInfiniteSlice_eq]
    exact (contMDiff_evaluate_mul_ofInfinite f x).comp (contMDiff_normOneSubgroupInclusion atlas)

end Langlands.Automorphic.GroupSchemeFunctions
