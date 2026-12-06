import Langlands.Shimura.PEL.HarrisKottwitzNormOneMatrix
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # Haar measure and central characters in the Harris norm-one matrix chart -/

noncomputable section

open NumberField Algebra MeasureTheory Measure
open scoped Classical Matrix.Norms.Operator

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

section Centre

variable {A : Type w} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- Every real point is the product of a central scalar and a norm-one point,
so commuting with the norm-one group detects centrality in the real group. -/
theorem mem_center_normOne_iff (z : G₁) :
    z ∈ Subgroup.center G₁ ↔ z.val ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff, Subgroup.mem_center_iff]
  constructor
  · intro hz g
    have ha : Commute (normalized σ g).val z.val :=
      congrArg Subtype.val (hz (normalized σ g))
    have hs : Commute (scalarPoint σ (scale σ g)) z.val :=
      Commute.symm ((Subgroup.mem_center_iff.mp (scalarCentral σ (scale σ g)).property) z.val)
    rw [← scalarPoint_mul_normalized σ g]
    exact hs.mul_left ha
  · exact fun hz g => Subtype.ext (hz g.val)

/-- The centre of the norm-one group is the intersection with the full real centre. -/
def normOneCenterEquiv :
    Subgroup.center G₁ ≃* (Subgroup.center G ⊓ normOne σ : Subgroup G) where
  toFun z := ⟨z.val.val, (mem_center_normOne_iff σ z.val).mp z.property, z.val.property⟩
  invFun z := ⟨⟨z.val, z.property.2⟩, (mem_center_normOne_iff σ _).mpr z.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end Centre

section MatrixMeasurableSpace

variable (n : ℕ) (I : Type u) [DecidableEq I] (d : I)

scoped instance harrisUnitaryBorelMeasurableSpace :
    MeasurableSpace (HarrisUnitaryGroup n I d) := borel _

scoped instance harrisUnitaryBorelSpace :
    BorelSpace (HarrisUnitaryGroup n I d) := ⟨rfl⟩

end MatrixMeasurableSpace

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "U" => ↥(HarrisUnitaryGroup n I d)
local notation "Z₁" => (Subgroup.center G ⊓ normOne σ : Subgroup G)

local notation "chart" => harrisNormOneMatrixChart D C

/-- Push forward a measure on the actual norm-one slice to the signature unitary group. -/
def harrisNormOneMatrixMeasure (hr : 3 ≤ n ∨ ∃ i, i ≠ d) (μ : Measure G₁) : Measure U :=
  Measure.map (chart hr) μ

theorem harrisNormOneMatrixMeasure_isHaar (hr : 3 ≤ n ∨ ∃ i, i ≠ d)
    (μ : Measure G₁) [IsHaarMeasure μ] :
    IsHaarMeasure (harrisNormOneMatrixMeasure D C hr μ) := by
  let : Module.Finite ℚ A := D.finite_rat
  exact (chart hr).isHaarMeasure_map μ

theorem harrisNormOneMatrixMeasure_memLp_iff (hr : 3 ≤ n ∨ ∃ i, i ≠ d)
    (μ : Measure G₁) (f : U → ℂ) :
    MemLp f 2 (harrisNormOneMatrixMeasure D C hr μ) ↔ MemLp (f ∘ chart hr) 2 μ :=
  (chart hr).toHomeomorph.toMeasurableEquiv.memLp_map_measure_iff

/-- The matrix centre identifies with the norm-one part of the full real centre. -/
def harrisNormOneMatrixCenterEquiv (hr : 3 ≤ n ∨ ∃ i, i ≠ d) : Subgroup.center U ≃* Z₁ :=
  (Subgroup.centerCongr (chart hr).symm.toMulEquiv).trans (normOneCenterEquiv σ)

/-- The restriction of a full central character in the norm-one matrix chart. -/
def harrisNormOneMatrixCentralCharacter (hr : 3 ≤ n ∨ ∃ i, i ≠ d) (χ : Subgroup.center G →* ℂˣ) :
    Subgroup.center U →* ℂˣ :=
  χ.comp ((Subgroup.inclusion (show Z₁ ≤ Subgroup.center G from inf_le_left)).comp
    (harrisNormOneMatrixCenterEquiv D C hr).toMonoidHom)

theorem continuous_harrisNormOneMatrixCentralCharacter (hr : 3 ≤ n ∨ ∃ i, i ≠ d)
    {χ : Subgroup.center G →* ℂˣ} (hχ : Continuous χ) :
    Continuous (harrisNormOneMatrixCentralCharacter D C hr χ) :=
  hχ.comp (((continuous_subtype_val.comp (chart hr).symm.continuous).comp
    continuous_subtype_val).subtype_mk _)

variable {V : Type h} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem harrisNormOneMatrixCentralCharacter_iff (hr : 3 ≤ n ∨ ∃ i, i ≠ d)
    (χ : Subgroup.center G →* ℂˣ)
    (π : G₁ →* (V →L[ℂ] V)) :
    (∀ (z : Subgroup.center G) (hz : z.val ∈ normOne σ) (x : V),
      π ⟨z.val, hz⟩ x = (χ z : ℂ) • x) ↔
    ∀ (z : Subgroup.center U) (x : V),
      π ((chart hr).symm z.val) x = (harrisNormOneMatrixCentralCharacter D C hr χ z : ℂ) • x := by
  let c := harrisNormOneMatrixCenterEquiv D C hr
  constructor
  · intro h z x
    exact h ⟨(c z).val, (c z).property.1⟩ (c z).property.2 x
  · intro h z hz x
    let a : Z₁ := ⟨z.val, z.property, hz⟩
    obtain ⟨z', hz'⟩ := c.surjective a
    have hg : (chart hr).symm z'.val = (⟨z.val, hz⟩ : G₁) :=
      Subtype.ext (congrArg (fun y : Z₁ => y.val) hz')
    have hχz : harrisNormOneMatrixCentralCharacter D C hr χ z' = χ z :=
      congrArg (fun y : Z₁ => χ (Subgroup.inclusion inf_le_left y)) hz'
    simpa only [hg, hχz] using h z' x

/-- The Haar, square-integrability and central character tests in matrix coordinates. -/
def HarrisNormOneMatrixTestsStatement (hr : 3 ≤ n ∨ ∃ i, i ≠ d)
    (μ : Measure G₁) (χ : Subgroup.center G →* ℂˣ)
    (π : G₁ →* (V →L[ℂ] V)) : Prop :=
  (IsHaarMeasure μ → IsHaarMeasure (harrisNormOneMatrixMeasure D C hr μ)) ∧
    (∀ f : U → ℂ, MemLp f 2 (harrisNormOneMatrixMeasure D C hr μ) ↔ MemLp (f ∘ chart hr) 2 μ) ∧
    ((∀ (z : Subgroup.center G) (hz : z.val ∈ normOne σ) (x : V),
        π ⟨z.val, hz⟩ x = (χ z : ℂ) • x) ↔
      ∀ (z : Subgroup.center U) (x : V),
        π ((chart hr).symm z.val) x = (harrisNormOneMatrixCentralCharacter D C hr χ z : ℂ) • x)

theorem harrisNormOneMatrixTests (hr : 3 ≤ n ∨ ∃ i, i ≠ d)
    (μ : Measure G₁) (χ : Subgroup.center G →* ℂˣ)
    (π : G₁ →* (V →L[ℂ] V)) :
    HarrisNormOneMatrixTestsStatement D C hr μ χ π := by
  refine ⟨?_, harrisNormOneMatrixMeasure_memLp_iff D C hr μ,
    harrisNormOneMatrixCentralCharacter_iff D C hr χ π⟩
  intro hμ
  let : IsHaarMeasure μ := hμ
  exact harrisNormOneMatrixMeasure_isHaar D C hr μ

end Langlands.Shimura.KottwitzReal
