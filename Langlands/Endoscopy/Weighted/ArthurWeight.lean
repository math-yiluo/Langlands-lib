import Langlands.Endoscopy.LocalHeight
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Arthur's relative weight and the two local heights -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.AlgebraicGeometry CategoryTheory MeasureTheory Plancherel
open scoped NNReal

universe u v w z

/-- Volume in the relative space. The input consists of the projections of `-H_P`. -/
def arthurWeight {I : Type u} [Finite I] {V : Type v} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (y : I → V) : ℝ :=
  μ.real (convexHull ℝ (Set.range y))

/-- Transport by a linear equivalence with an explicit change of Haar measure,
followed by positive dilation and a common translation. -/
def WeightTransportStatement : Prop :=
  ∀ {I : Type u} [Finite I] {V : Type v} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    (μ : Measure V) [μ.IsAddHaarMeasure] (ν : Measure W) [ν.IsAddHaarMeasure]
    (e : V ≃ₗ[ℝ] W) (c : ℝ≥0), 0 < c → ν = c • μ.map e →
    ∀ (r : ℝ), 0 < r → ∀ (t : W) (y : I → V),
      arthurWeight ν (fun i => t + r • e (y i)) =
        (c : ℝ) * r ^ Module.finrank ℝ V * arthurWeight μ y

section Heights
variable {F : Type z} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (M : GroupScheme (Spec (CommRingCat.of F)))

/-- The height in valuation units, with a minus sign on the integer order. -/
def valuationHeight (m : GroupScheme.rationalPoints M) : GroupScheme.rationalCharacters M →+ ℝ :=
  -((Int.castAddHom ℝ).comp (rationalCharacterValuation M m).toAdd)

end Heights

/-- Character evaluation, projected vertices and relative volumes for the same family
of Levi factors, with projections intertwining the chosen linear equivalence. -/
def LocalHeightWeightStatement : Prop :=
  ∀ {F : Type z} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (M : GroupScheme (Spec (CommRingCat.of F))),
    let l := Real.log (LocalField.residueCardinality F : ℝ)
    (∀ (m : GroupScheme.rationalPoints M) (χ : GroupScheme.rationalCharacters M),
      Real.log (LocalField.residueNormalizedAbsoluteValue F
        (GroupScheme.rationalCharacterEval χ m : F)) = (localHeight M m).toAdd χ ∧
      (localHeight M m).toAdd χ = l * valuationHeight M m χ) ∧
    ∀ {I : Type u} [Finite I] {V : Type v} [NormedAddCommGroup V]
      [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
      {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
      [MeasurableSpace W] [BorelSpace W]
      (μ : Measure V) [μ.IsAddHaarMeasure] (ν : Measure W) [ν.IsAddHaarMeasure]
      (e : V ≃ₗ[ℝ] W) (c : ℝ≥0), 0 < c → ν = c • μ.map e →
      ∀ (π : (GroupScheme.rationalCharacters M →+ ℝ) →ₗ[ℝ] V)
        (π' : (GroupScheme.rationalCharacters M →+ ℝ) →ₗ[ℝ] W),
        (∀ h, π' h = e (π h)) → ∀ m : I → GroupScheme.rationalPoints M,
          let y := fun i => π (-(valuationHeight M (m i)))
          let y' := fun i => π' (-(localHeight M (m i)).toAdd)
          (∀ i, y' i = l • e (y i)) ∧
          arthurWeight ν y' = (c : ℝ) * l ^ Module.finrank ℝ V * arthurWeight μ y

local instance : ((2 : ℝ≥0) • (volume : Measure ℝ)).IsAddHaarMeasure :=
  Measure.IsAddHaarMeasure.nnreal_smul _ (by norm_num)

/-- A translated and log-scaled segment with twice Lebesgue measure. -/
example (h : WeightTransportStatement.{0,0,0}) (q : ℕ) (hq : 1 < q) (t : ℝ) :
    arthurWeight ((2 : ℝ≥0) • (volume : Measure ℝ))
      (fun i : Bool => t + Real.log (q : ℝ) * (if i then 3 else 0)) =
        6 * Real.log (q : ℝ) := by
  have hl : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq)
  have he := h volume ((2 : ℝ≥0) • (volume : Measure ℝ)) (LinearEquiv.refl ℝ ℝ)
    2 (by norm_num) (by
      change _ = (2 : ℝ≥0) • Measure.map id volume
      rw [Measure.map_id]) _ hl t (fun i : Bool => if i then 3 else 0)
  have hr : Set.range (fun i : Bool => if i then (3 : ℝ) else 0) = {0, 3} := by
    ext x
    simp
  simp only [arthurWeight, LinearEquiv.refl_apply, smul_eq_mul, hr, convexHull_pair,
    segment_eq_Icc (by norm_num : (0 : ℝ) ≤ 3), Real.volume_real_Icc,
    Module.finrank_self, pow_one, NNReal.coe_ofNat] at he
  rw [arthurWeight, he]
  norm_num
  ring

/-- The unique point of the zero-dimensional relative space, with mass three. -/
example :
    let V := Fin 0 → ℝ
    let μ : Measure V := (3 : ℝ≥0) • volume
    letI : μ.IsAddHaarMeasure := Measure.IsAddHaarMeasure.nnreal_smul _ (by norm_num)
    Module.finrank ℝ V = 0 ∧ μ.real Set.univ = 3 ∧
      arthurWeight μ (fun _ : Unit => (0 : V)) = 3 := by
  simp only [arthurWeight, Set.range_const, Measure.real,
    show ({0} : Set (Fin 0 → ℝ)) = Set.univ from Set.eq_univ_of_forall fun x =>
      Set.mem_singleton_iff.mpr (Subsingleton.elim x 0)]
  simp [volume_pi]

end Langlands.Endoscopy.Weighted
