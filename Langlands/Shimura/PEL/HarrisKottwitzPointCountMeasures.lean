import Langlands.Algebra.RegularTrace
import Langlands.Shimura.PEL.HarrisKottwitzSimilitudeField
import Langlands.Shimura.PEL.HarrisKottwitzTamagawa
import Langlands.Shimura.Unitary.KottwitzOrbitalCentralizer

/-! # Tamagawa densities for the Harris point count -/

noncomputable section

open Filter MeasureTheory NumberField
open Langlands.Global Langlands.TraceFormula
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzGlobal
open scoped BigOperators Classical ENNReal NNReal TensorProduct Langlands.Shimura.KottwitzLocal

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "σℚ" => D.rationalInvolution

/-- The self-dual density on a tangent basis for the rational pairing
`Tr_{A/ℚ}(XY)/(2n)`. The multiplier coordinate of a tangent vector is
determined by its algebra coordinate. -/
def finiteTraceDensity (_D : CentralSimpleUnitaryData E K A n)
    (v : Global.FinitePlace ℚ) {d : ℕ}
    (b : Fin d → (FiniteCompletion ℚ v ⊗[ℚ] A) × FiniteCompletion ℚ v) : ℝ≥0 :=
  let k := FiniteCompletion ℚ v
  Real.toNNReal (Real.sqrt ‖(Matrix.of fun i j =>
    Langlands.Algebra.regularTrace k (k ⊗[ℚ] A) ((b i).1 * (b j).1) / (2 * (n : k))).det‖)

/-- The finite Haar density from the trace form, read on shrinking Cayley boxes
at the identity. With `x = 1` and `includePoint = id` this gives the density on
the whole group. For a point centralizer `includePoint` is the inclusion. -/
def HasFiniteTraceDensity (v : Global.FinitePlace ℚ) (x : (σℚ).Points (FiniteCompletion ℚ v))
    {H : Type} [MeasurableSpace H] (includePoint : H → (σℚ).Points (FiniteCompletion ℚ v))
    (μ : Measure H) : Prop :=
  let k := FiniteCompletion ℚ v
  let R := v.adicCompletionIntegers ℚ
  let Tangent := IsCentralizerTangent (σ := D.toSecondKindInvolution) (AlgHom.id ℚ k) x
  ∃ (d : ℕ) (b : Fin d → (k ⊗[ℚ] A) × k),
    (∀ i, Tangent (b i)) ∧
    (∀ z, Tangent z → ∃! a : Fin d → k, z = ∑ i, a i • b i) ∧
    0 < finiteTraceDensity D v b ∧
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      let box := {g : H | ∃ a : Fin d → R, (∀ i, a i ∈ IsLocalRing.maximalIdeal R ^ m) ∧
        IsCayleyPoint (σ := D.toSecondKindInvolution) (∑ i, (a i : k) • b i) (includePoint g)}
      μ box = (finiteTraceDensity D v b : ℝ≥0∞) *
        (Ideal.absNorm v.asIdeal : ℝ≥0∞)⁻¹ ^ (m * d)

/-- On removing the positive scalar by the logarithm of the multiplier,
the scalar tangent is `1/2`. Its trace length is the density factor for the
remaining skew tangent space. -/
def traceDensityModuloSplitCentre (_D : CentralSimpleUnitaryData E K A n) : ℝ :=
  Real.sqrt ((n : ℝ) * (Module.finrank ℚ E : ℝ)) / 2

/-- The convergence factors for the rational centralizer. Its centre field is
generated over the CM centre by the underlying similitude. -/
def centralizerArtinFactors (hD : D.IsDivision) (γ : (σℚ).similitudes) :
    (Global.FinitePlace ℚ → ℝ≥0) × ℝ≥0 :=
  letI := D.finite
  letI := D.similitudeSubfieldField γ hD
  letI : NumberField (D.similitudeSubfield γ) := NumberField.of_module_finite K _
  letI := D.similitudeSubfieldBaseAlgebra γ
  letI : IsScalarTower E K (D.similitudeSubfield γ) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let L₀ : Subfield (D.similitudeSubfield γ) := (D.similitudeSubfieldFixed γ hD).toSubfield
  letI : NumberField L₀ := NumberField.of_module_finite ℚ _
  (similitudeConvergenceFactor L₀ (D.similitudeSubfield γ),
    similitudeConvergenceResidue L₀ (D.similitudeSubfield γ))

variable {Φ : (E →+* ℝ) → (K →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

private abbrev RealMatrices := (E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ

private def realSkewTangent : Submodule ℝ (RealMatrices (E := E) (n := n)) where
  carrier := {X | harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished X = -X}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished X = -X at hX
    change harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished Y = -Y at hY
    change harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished (X + Y) = -(X + Y)
    rw [AlgebraInvolution.apply_add, hX, hY, neg_add]
  smul_mem' r X hX := by
    change harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished X = -X at hX
    change harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished (r • X) = -(r • X)
    rw [AlgebraInvolution.apply_smul, hX, smul_neg]

/-- The Harris group Tamagawa measure on `G₁ × G(𝔸_f)` and its rational quotient.
The same Haar measure with the finite part scaled to give `KU` mass one has the
product normalization of the trace formula. -/
structure HarrisTamagawaMeasure (KU : CompactOpenLevel ((σℚ).FiniteAdelicPoints)) where
  localBase : ∀ v : Global.FinitePlace ℚ, Set ((σℚ).Points (FiniteCompletion ℚ v))
  localHaar : ∀ v : Global.FinitePlace ℚ, Measure ((σℚ).Points (FiniteCompletion ℚ v))
  localHaar_spec : ∀ v, (localHaar v).IsHaarMeasure ∧
    HasFiniteTraceDensity D v 1 id (localHaar v)
  finite : Measure ((σℚ).FiniteAdelicPoints)
  finiteHaar : finite.IsHaarMeasure
  finiteProduct : IsTamagawaFiniteProduct (fun v => (σℚ).finiteLocalMap v) localBase localHaar
    (similitudeConvergenceFactor E K) (similitudeConvergenceResidue E K) finite
  real : Measure (KottwitzReal.normOne σℚ)
  realHaar : real.IsHaarMeasure
  realDensity : KottwitzReal.HasTraceDensity real (fun g => KottwitzReal.pointMatrices D C g.val)
    (realSkewTangent D C) (traceDensityModuloSplitCentre D)
  ambient : Measure (QuotientPoints σℚ)
  rectangle (B : Set (KottwitzReal.normOne σℚ)) (L : Set ((σℚ).FiniteAdelicPoints)) :
    MeasurableSet B → MeasurableSet L → ambient (B ×ˢ L) = real B * finite L
  atLevel : IsProductHaar σℚ real KU.subgroup ((finite (KU.subgroup : Set _))⁻¹ • ambient)
  covolume : TamagawaCovolume (rationalSubgroup σℚ) ambient

end Langlands.Shimura.PEL.KottwitzPointCount
