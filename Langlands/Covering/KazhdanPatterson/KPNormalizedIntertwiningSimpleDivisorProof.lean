import Langlands.Covering.KazhdanPatterson.KPSimpleDivisorRebaseWithExponent
import Langlands.Covering.KazhdanPatterson.KPSimpleDivisorSelectedEvaluation
import Langlands.Covering.KazhdanPatterson.KPSimpleSelectedCompletion
import Langlands.Covering.KazhdanPatterson.KPSimpleTamePlaceStep
import Langlands.Covering.KazhdanPatterson.KPStarLongIntertwiningHolomorphy

/-! # The simple-root divisor identity for normalized KP intertwining

See `KPNormalizedIntertwiningSimpleDivisorProof.md`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Filter NumberField Langlands.Global Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic Langlands.Global.AdelicCoordinateExhaustion
open Langlands.Global.CompletionPadic Langlands.Global.HeckeEulerProduct
open Langlands.Global.RankinSelbergGlobal.RectangleTate Langlands.LocalFactor.PadicAbelian
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open NormalizedTwoCocycle.Extension (inl)
open scoped NNReal Classical _root_.Topology

attribute [local instance] trivialCoefficientAction completionMeasurableSpace completionBorelSpace
  completionSecondCountable completionLocallyCompact

universe u

private theorem exists_simpleDivisor_dominance_bound {n r : ℕ} [NeZero n] (l : Fin r → ℝ) :
    ∃ B : ℝ, ∀ z : ℂ, B < z.re →
      IsKPEisensteinDominant (fun k => l k + (kpSimpleDivisorParameter n z k).re) := by
  let d (q : Fin r × Fin r) := (n : ℝ) * (1 + l q.2 - l q.1)
  obtain ⟨B, hB⟩ := (Set.finite_range d).bddAbove
  refine ⟨B, fun z hz i j hij => ?_⟩
  have h := (hB (Set.mem_range_self (i, j))).trans_lt hz
  have hgap := congrArg Complex.re (kpSimpleDivisorParameter_gap hij z (n := n))
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.sub_re, zero_mul, sub_zero] at hgap
  change (n : ℝ) * (1 + l j - l i) < z.re at h
  rw [← hgap] at h
  have h' := lt_of_mul_lt_mul_left h (Nat.cast_nonneg n)
  linarith

variable {K : Type u} [Field K] [NumberField K]

private def finiteIntegersCompacts (v : Langlands.Global.FinitePlace K) :
    TopologicalSpace.PositiveCompacts (FiniteCompletion K v) :=
  ⟨⟨v.adicCompletionIntegers K, isCompact_adicCompletionIntegers K v⟩, by
    change (interior (v.adicCompletionIntegers K : Set (FiniteCompletion K v))).Nonempty
    have ho : IsOpen (v.adicCompletionIntegers K : Set (FiniteCompletion K v)) :=
      Valued.isOpen_valuationSubring (FiniteCompletion K v)
    rw [ho.interior_eq]
    exact ⟨0, zero_mem _⟩⟩

private theorem trivial_normPower_local_quotient (v : Langlands.Global.FinitePlace K) (z : ℂ) :
    let χ := (1 : HeckeCharacter K) * HeckeCharacter.normPower K z
    lFactor (topologicalData v) (χ.finiteComponent v) 0 /
      lFactor (topologicalData v) (χ.finiteComponent v) 1 = (kpFiniteEulerRatio v z)⁻¹ := by
  dsimp only
  rw [finiteTateFactor_mul_normPower, finiteTateFactor_mul_normPower, zero_add, add_comm 1 z]
  have h : (topologicalData v).multiplicativeConductor ((1 : HeckeCharacter K).finiteComponent v) = 0 :=
    ((topologicalData v).multiplicativeConductor_eq_zero_iff _).mpr (fun _ _ => rfl)
  have h1 : (((1 : HeckeCharacter K).finiteComponent v (uniformizerUnit (topologicalData v)) : ℂˣ) : ℂ) = 1 := rfl
  simp [lFactor_eq, coeff, h, h1, kpFiniteEulerRatio, div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 2300000 in
private theorem kpSimpleDivisorEulerIntegral : WeilHilbertSymbol.KPSimpleDivisorEulerIntegralWithExponentStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J₀ hJ s hs hcoeff hTor D _ _ hOpen hπ ε hε σ hσ hA
    μ hμ ω hω l hl i j hij hχ f hf g Λ hΛ
  classical
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let : MeasurableSpace (Adeles K) := borel _
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  let p := kpNumberFieldAdelicProjection D
  let G (z : ℂ) := flatBorelFamily p f (kpSimpleDivisorParameter n z)
  let ν (v : Langlands.Global.FinitePlace K) := Measure.addHaarMeasure (finiteIntegersCompacts v)
  let : ∀ v, (ν v).IsAddHaarMeasure := fun v =>
    inferInstanceAs (Measure.addHaarMeasure (finiteIntegersCompacts v)).IsAddHaarMeasure
  have hν (v : Langlands.Global.FinitePlace K) : ν v (v.adicCompletionIntegers K) = 1 :=
    Measure.addHaarMeasure_self (K₀ := finiteIntegersCompacts v)
  obtain ⟨S, hne, _, hS, hRight, hSelected⟩ :=
    WeilHilbertSymbol.kpSimpleDivisorSelectedEvaluation hζ c hc ρ hJ s hs hOpen hπ σ hσ
      hcoeff ε hε ω hω hij hχ f hf g ∅
  obtain ⟨hHol, hLim, hRestrict⟩ := hSelected (fun v => ν v.1) (fun v => hν v.1)
  let J := kpSimpleSelectedEulerValue D hne S (fun v => ν v.1) f g
  let C := (kpSelectedPlaceCovolume K : ℂ)⁻¹
  change DifferentiableOn ℂ J {z : ℂ | 0 < z.re} at hHol
  change Tendsto (fun u : ℝ => J (u : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (f g)) at hLim
  refine ⟨fun z => C * J z, hHol.const_mul C, tendsto_const_nhds.mul hLim, ?_⟩
  obtain ⟨B₀, hDom⟩ := exists_simpleDivisor_dominance_bound (n := n) l
  obtain ⟨B₁, hPProd⟩ := exists_hasProd_kpPartialSphericalFactor (1 : HeckeCharacter K)
  obtain ⟨B₂, hComplete⟩ := kpSimpleSelectedCompletion Λ hΛ
  let B := max (max B₀ B₁) (max B₂ 0)
  refine ⟨B, fun z hz => ?_⟩
  have hz₀ : B₀ < z.re := (le_max_left B₀ B₁).trans (le_max_left _ _) |>.trans_lt hz
  have hz₁ : B₁ < z.re := (le_max_right B₀ B₁).trans (le_max_left _ _) |>.trans_lt hz
  have hz₂ : B₂ < z.re := (le_max_left B₂ 0).trans (le_max_right _ _) |>.trans_lt hz
  have hzpos : 0 < z.re := (le_max_right B₂ 0).trans (le_max_right _ _) |>.trans_lt hz
  have hProd := (hPProd S z hz₁).1.congr_fun (fun v => (trivial_normPower_local_quotient v.1 z).symm)
  let ι := ↥(permutationInversions r (Equiv.swap i j)⁻¹)
  let b := borelIntertwiningIntegrand U (Equiv.swap i j) (G z) g
  let μI := Measure.pi fun _ : ι => μ
  have hBound := kpEisensteinSection_exists_norm_le_iwasawaWeight D hA hOpen hπ c σ hσ hω hl hf
  obtain ⟨M, _, hM⟩ := hBound.flatBorelFamily D (kpSimpleDivisorParameter n z)
  have hfcont := ((mem_borelInducedFunctions p U _ _ ω f).mp (Submodule.mem_inf.mp hf).1).1
  have hp := kpNumberFieldAdelicProjection_continuous D hOpen hπ
  have hcont : Continuous (G z) := continuous_flatBorelFamily_apply hp hfcont _
  have hInt : Integrable b μI := integrable_borelIntertwiningIntegrand_of_sphericalBound
    D hOpen hπ hA σ hσ μ hμ (hDom z hz₀) hcont hM (Equiv.swap i j) g
  have hGsec (z' : ℂ) : G z' ∈ kpEisensteinSections D c σ hOpen hπ hA hσ
      (kpEisensteinTwist D c (kpSimpleDivisorParameter n z') ω) :=
    flatBorelFamily_mem_kpEisensteinSections D c hOpen hπ hA σ hσ hf _
  have hGen (z' : ℂ) (a : rootsOfUnity n K) (y : D.cocycle.Extension) :
      G z' (inl D.cocycle a * y) = (ε a : ℂ) * G z' y :=
    kpEisensteinSection_isGenuine D σ c hOpen hπ hA hσ
      (IsKPEisensteinCharacter.twist D c hOpen hπ hσ hω _) (hGsec z') a y
  have hDiag (z' : ℂ) (a : Fin r → Kˣ) (y : D.cocycle.Extension) :
      G z' (σ (diagonalMatrixUnits K a) * y) = G z' y :=
    (mem_rationalTorusInvariantFunctions σ (G z')).mp (Submodule.mem_inf.mp (hGsec z')).2 a y
  have hUpper (z' : ℂ) (X : Matrix (Fin r) (Fin r) (Adeles K)) (y : D.cocycle.Extension) :
      G z' (borelUnipotentLift U X * y) = G z' y := by
    let L := kpRestrictedUpperUnipotentLift D hA
    have hL : IsCompatibleBorelLift U L := isCompatibleBorelLift_kpRestrictedUpperUnipotentLift D hA U
    rw [borelUnipotentLift_eq_compatible U L hL]
    exact invariant_borelLift_of_block U L hL (G z')
      (((mem_borelInducedFunctions p U _ _ _ (G z')).mp (Submodule.mem_inf.mp (hGsec z')).1).2.2.2.2) _ _
  let k (v : ℂ × D.cocycle.Extension) : (Fin r → ℂ) × D.cocycle.Extension :=
    (kpSimpleDivisorParameter n v.1, v.2)
  have hk : Continuous k :=
    ((differentiable_kpSimpleDivisorParameter n r).continuous.comp continuous_fst).prodMk continuous_snd
  have hG : Continuous (Function.uncurry G) := by
    have h := (continuous_flatBorelFamily hp hfcont).comp hk
    exact h
  have hCov := WeilHilbertSymbol.kpSimpleCorootPowerCovariance hζ c hc ρ hJ s hs hOpen hπ σ hσ
    hcoeff ω hne hij hχ f hf
  have hFull : (∫ y, b y ∂μI) = kpPartialSphericalFactor (1 : HeckeCharacter K) S z *
      ∫ y in integralOutside ι S, b y ∂μI := by
    refine integral_eq_hasProd_mul_setIntegral μI S hInt hProd ?_
    intro T hST v hvT
    have hTame (w : KTheory.NumberFieldPlace K) (hw : w ∉ WeilHilbertSymbol.kpRootLevelPlaces T) :
        w ∈ kpNumberFieldTamePlaces n := by
      apply hS w
      cases w with
      | inl w => exact fun hm => hw (hST hm)
      | inr _ => exact fun _ => hw trivial
    have hRightT (z' : ℂ) (y k : D.cocycle.Extension)
        (hk : k ∈ D.liftedLevelAway (WeilHilbertSymbol.kpRootLevelPlaces T)) :
        G z' (y * k * g) = G z' (y * g) := by
      apply hRight z' y k
      obtain ⟨a, ha, haq, rfl⟩ := D.mem_liftedLevelAway_iff.mp hk
      refine D.mem_liftedLevelAway_iff.mpr ⟨a, ha, fun w hw => haq w ?_, rfl⟩
      cases w with
      | inl w => exact hST hw
      | inr _ => trivial
    rw [Finset.cons_eq_insert]
    exact WeilHilbertSymbol.kpSimpleTamePlaceStep hζ c hc ρ hJ s hs hOpen hπ σ hσ
      hcoeff ε hε μ hμ ν hν hij.symm hne T hTame G g hG hGen hDiag hUpper hRightT
      (fun z' a b y => hCov a b z' y) v.1 hvT z hzpos
  have hSel := hRestrict μ hμ z
  have hL := (hComplete S z hz₂).2
  change Λ (1 + z) * (∫ y, b y ∂μI) = Λ z * (C * J z)
  rw [hFull, ← mul_assoc, hL, mul_assoc]
  exact congrArg (Λ z * ·) hSel

/-- The normalized simple intertwining operator is the identity on the root divisor. -/
theorem kpNormalizedIntertwiningSimpleDivisor : KPNormalizedIntertwiningSimpleDivisorStatement.{u} :=
  WeilHilbertSymbol.kpSimpleDivisorRebaseWithExponent kpSimpleDivisorEulerIntegral

end Langlands.KazhdanPatterson
