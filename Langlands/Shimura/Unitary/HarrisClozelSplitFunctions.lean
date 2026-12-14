import Langlands.Shimura.Unitary.HarrisClozelMatchingFactors

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2400000

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported TensorProduct

namespace Langlands.Shimura.HarrisClozel
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.ClozelRealPlace
open Langlands.Analysis.OperatorIdeals
open scoped CategoryTheory.MonObj

open Langlands.Automorphic.GroupSchemeFunctions Langlands.Shimura.KottwitzLocal
open FiniteUnitary Langlands.Algebra Filter
open scoped Classical
variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

open Langlands.Global.AdelicFunctoriality Langlands.HarmonicAnalysis
open scoped PlaceFactor
set_option hygiene false in
local notation "Gd" => divisionGroup (E := F) (A := A)

variable [FiniteDimensional E A]
  [IsCMField F] (v : Global.FinitePlace E) (p : Global.FinitePlace F)
  [hp : p.asIdeal.LiesOver v.asIdeal] (hs : IsSplitPlace E F v)
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (e : PlaceGroupPoints F Gd (.inr p) ≃ₜ* H)

local notation "Gp" => PlaceGroupPoints F Gd (.inr p)
local notation "Gp'" => PlaceGroupPoints F Gd (.inr (conjFinitePlace E p))
local notation "θ" => divisionLocalInvolutionContinuous D p
local notation "s" => splitFactorContinuousEquiv (A := A) v p hs
local notation "sU" => splitUnitaryFactorEquiv D v p hs

/-- Put the two split tests in their CM positions, extending by zero elsewhere. -/
def splitDivisionFunctions (b : Fin 2 → SchwartzBruhat H) :
    ∀ w : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr w) → ℂ :=
  Function.update (Function.update (fun _ _ => 0) p (b 0 ∘ e))
    (conjFinitePlace E p) (b 1 ∘ (θ).trans e)

include hs in
omit [FiniteDimensional E A] [IsTopologicalGroup H] [Algebra E (Adeles F)]
  [IsScalarTower E F (Adeles F)] [IsScalarTower E F A] [Algebra.IsCentral F A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)] in
theorem splitDivisionFunctions_apply (b : Fin 2 → SchwartzBruhat H) :
    splitDivisionFunctions D p e b p = b 0 ∘ e ∧
    splitDivisionFunctions D p e b (conjFinitePlace E p) = b 1 ∘ (θ).trans e := by
  have hn : p ≠ conjFinitePlace E p := (splitPlaceConjugatePair E F v hs p hp).1
  unfold splitDivisionFunctions
  rw [Function.update_of_ne hn, Function.update_self, Function.update_self]
  exact ⟨rfl, rfl⟩

variable [MeasurableSpace H] [BorelSpace H] (m : Measure H) [m.IsHaarMeasure]

/-- Use convolution in the chosen coordinates of the first component. -/
def splitUnitaryFunction (b : Fin 2 → SchwartzBruhat H) :
    (D.involution.baseChange (v.adicCompletion E)).unitary → ℂ :=
  convolutionProduct m b ∘ (sU).symm.trans e

private theorem preserving_inverse_map {X Y : Type} [Group X] [Group Y]
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] (a : X ≃ₜ* Y) (mY : Measure Y) :
    MeasurePreserving a (Measure.map a.symm mY) mY := by
  refine ⟨a.continuous.measurable, ?_⟩
  rw [Measure.map_map (show Measurable (⇑a) from a.continuous.measurable)
    (show Measurable (⇑a.symm) from a.symm.continuous.measurable)]
  rw [show (⇑a ∘ ⇑a.symm) = id from funext a.apply_symm_apply, Measure.map_id]

include hs in
/-- A fixed pair of Haar measures works for all tests in the chosen split chart.
In particular the coordinate group may be a general linear group. -/
theorem exists_split_matching_measures :
    ∃ (mD : Measure (v.adicCompletion E ⊗[E] A)ˣ)
      (mU : Measure (D.involution.baseChange (v.adicCompletion E)).unitary),
    mD.IsHaarMeasure ∧ mU.IsHaarMeasure ∧ ∀ b : Fin 2 → SchwartzBruhat H,
    IsMatchingFactor D v mD mU (splitDivisionFunctions D p e b) (splitUnitaryFunction D v p hs e m b) := by
  obtain ⟨h1, h2, h3⟩ := divisionGroupPlace_topology (A := A) p
  obtain ⟨h1', h2', h3'⟩ := divisionGroupPlace_topology (A := A) (conjFinitePlace E p)
  let m₀ : Measure Gp := Measure.map e.symm m
  let m₁ : Measure Gp' := Measure.map (θ).symm m₀
  have hm₀ : m₀.IsHaarMeasure := e.symm.isHaarMeasure_map m
  have hm₁ : m₁.IsHaarMeasure := (θ).symm.isHaarMeasure_map m₀
  have hθ : MeasurePreserving θ m₁ m₀ := preserving_inverse_map θ m₀
  have he : MeasurePreserving e m₀ m := preserving_inverse_map e m
  refine ⟨Measure.map (s).symm (m₀.prod m₁), Measure.map sU m₀,
    (s).symm.isHaarMeasure_map _, (sU).isHaarMeasure_map _, ?_⟩
  intro b
  obtain ⟨h₀, h₁⟩ := splitDivisionFunctions_apply D v p hs e b
  refine ⟨?_, ⟨(convolutionProduct m b).locallyConstant.comp_continuous ((sU).symm.trans e).continuous,
    (convolutionProduct m b).hasCompactSupport.comp_homeomorph ((sU).symm.trans e).toHomeomorph⟩, ?_⟩
  · intro w
    rcases (splitPlaceConjugatePair E F v hs p hp).2.2 w.1 w.2 with hw | hw
    · rw [hw, h₀]
      exact ⟨(b 0).locallyConstant.comp_continuous e.continuous,
        (b 0).hasCompactSupport.comp_homeomorph e.toHomeomorph⟩
    · rw [show w.1 = conjFinitePlace E p from hw, h₁]
      exact ⟨(b 1).locallyConstant.comp_continuous ((θ).trans e).continuous,
        (b 1).hasCompactSupport.comp_homeomorph ((θ).trans e).toHomeomorph⟩
  · intro a ha hr
    let φ₀ : Gp → ℂ := b 0 ∘ e
    let φ₁ : Gp' → ℂ := b 1 ∘ (θ).trans e
    have hd : finiteDivisionProduct v (splitDivisionFunctions D p e b) =
        fun x => φ₀ (s x).1 * φ₁ (s x).2 := by
      funext x
      rw [finiteDivisionProduct_split v _ p hs, h₀, h₁]
    have hb : φ₁ ∘ (θ).symm = b 1 ∘ e := by
      funext x
      change b 1 (e (θ ((θ).symm x))) = _
      rw [ContinuousMulEquiv.apply_symm_apply]
      rfl
    have hu : splitUnitaryFunction D v p hs e m b =
        fun x => Hecke.convolutionIntegral m₀ φ₀ (φ₁ ∘ (θ).symm) ((sU).symm x) := by
      funext x
      unfold φ₀
      rw [hb, Hecke.convolutionIntegral_comp_continuousMulEquiv e m₀ (b 0) (b 1), he.map_eq]
      rfl
    rw [hd, hu]
    intro y₀ hy₀ rD rU gU hgU
    exact isPlaceFactorStableMatching_split D p ha hr _ ⟨v, liesOver_under v⟩ hs hθ φ₀ φ₁
      ((b 0).continuous.comp e.continuous) ((b 1).continuous.comp ((θ).trans e).continuous)
      ((b 0).hasCompactSupport.comp_homeomorph e.toHomeomorph)
      ((b 1).hasCompactSupport.comp_homeomorph ((θ).trans e).toHomeomorph) hy₀ rD rU gU hgU

end Langlands.Shimura.HarrisClozel
