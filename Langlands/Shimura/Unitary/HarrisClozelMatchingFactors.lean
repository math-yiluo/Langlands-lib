import Langlands.Shimura.Unitary.HarrisClozelExceptionalComparison
import Langlands.Shimura.Unitary.HarrisClozelNonsplitPair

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

/-- Factorwise test conditions at one place of the real subfield. The division
family is only inspected at the CM places over this place. -/
def IsMatchingFactor (v : Global.FinitePlace E) (mD : Measure (v.adicCompletion E ⊗[E] A)ˣ)
    (mU : Measure (D.involution.baseChange (v.adicCompletion E)).unitary)
    (φ : ∀ w : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr w) → ℂ)
    (f : (D.involution.baseChange (v.adicCompletion E)).unitary → ℂ) : Prop :=
  (∀ w : FinitePlacesAbove F v, IsLocallyConstant (φ w.1) ∧ HasCompactSupport (φ w.1)) ∧
  (IsLocallyConstant f ∧ HasCompactSupport f) ∧
  ∀ (a : Aˣ) (ha : a ∈ D.involution.unitary) (hr : IsRegular F A a),
    IsPlaceFactorStableMatching D ha hr (v.under (𝓞 ℚ)) ⟨v, liesOver_under v⟩
      mD mU (finiteDivisionProduct v φ) f

variable (φ : Global.FinitePlace E → ∀ w : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr w) → ℂ)
  (f : ∀ v : Global.FinitePlace E, (D.involution.baseChange (v.adicCompletion E)).unitary → ℂ)

/-- For each CM place use the family chosen at the place below it. -/
def combineDivisionTests (w : Global.FinitePlace F) : PlaceGroupPoints F Gd (.inr w) → ℂ :=
  φ (w.under (𝓞 E)) w

section Combine
omit [IsTotallyReal E] [IsTotallyComplex F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [Algebra.IsCentral F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)] [FiniteDimensional E A]

omit [NumberField E] [Algebra E A] [IsScalarTower E F A] in
theorem combineDivisionTests_apply (v : Global.FinitePlace E) (w : FinitePlacesAbove F v) :
    combineDivisionTests φ w.1 = φ v w.1 := by
  unfold combineDivisionTests
  rw [finitePlacesAbove_under v w]


theorem finiteDivisionProduct_combineDivisionTests (v : Global.FinitePlace E) :
    finiteDivisionProduct v (combineDivisionTests φ) = finiteDivisionProduct v (φ v) := by
  funext y
  unfold finiteDivisionProduct
  exact Finset.prod_congr rfl fun w _ => congrFun (combineDivisionTests_apply φ v w) _
end Combine

/-- Independently chosen local matches give a matching finite family. -/
theorem isMatchingFiniteFamily_combineDivisionTests
    (mD : ∀ v : Global.FinitePlace E, Measure (v.adicCompletion E ⊗[E] A)ˣ)
    (mU : ∀ v : Global.FinitePlace E, Measure (D.involution.baseChange (v.adicCompletion E)).unitary)
    (t : Finset (Global.FinitePlace ℚ))
    (h : ∀ v : Global.FinitePlace E, v.under (𝓞 ℚ) ∈ t → IsMatchingFactor D v (mD v) (mU v) (φ v) (f v)) :
    IsMatchingFiniteFamily D mD mU t (combineDivisionTests φ) f := by
  have hv : ∀ q ∈ t, ∀ v : FinitePlacesAbove E q, v.1.under (𝓞 ℚ) ∈ t := by
    intro q hq v
    rwa [finitePlacesAbove_under q v]
  refine ⟨?_, fun q hq v => (h v.1 (hv q hq v)).2.1, ?_⟩
  · intro w hw
    exact (h _ ((inr_mem_divisionTestPlaces E F t w).mp hw)).1 ⟨w, liesOver_under w⟩
  · intro q hq v a ha hr
    rw [finiteDivisionProduct_combineDivisionTests]
    intro y₀ hy₀ rD rU gU hgU
    exact (h v.1 (hv q hq v)).2.2 a ha hr hy₀ rD rU gU hgU

variable [IsCMField F] {f}
  {ψ : ∀ w : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr w) → ℂ}

section Split
variable (q : Langlands.Global.FinitePlace ℚ)
  (v : FinitePlacesAbove E q) (p : Langlands.Global.FinitePlace F)
  [hp : p.asIdeal.LiesOver v.1.asIdeal] (hs : FiniteUnitary.IsSplitPlace E F v.1)
  {Δ : Type} [DivisionRing Δ] [Algebra (FiniteCompletion F p) Δ]
  (t : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p] Δ)
  [TopologicalSpace Δ] [IsModuleTopology (FiniteCompletion F p) Δ] [IsTopologicalGroup Δˣ]

private local instance : MeasurableSpace Δˣ := borel _
private local instance : BorelSpace Δˣ := ⟨rfl⟩

local notation "Gp" => PlaceGroupPoints F Gd (.inr p)
local notation "Gp'" => PlaceGroupPoints F Gd (.inr (conjFinitePlace E p))
local notation "e" => finiteAlgebraLocalChartContinuousEquiv F A p t
local notation "θ" => divisionLocalInvolutionContinuous D p
local notation "s" => splitFactorContinuousEquiv (A := A) v.1 p hs
local notation "sU" => splitUnitaryFactorEquiv D v.1 p hs

variable (m : Measure Δˣ) [m.IsHaarMeasure]
  {b : Fin 2 → SchwartzBruhat Δˣ}

theorem IsSplitChartPair.matchingFactor (h : IsSplitChartPair D q v p hs t m ψ f b)
    {m₀ : Measure Gp} [m₀.IsHaarMeasure] {m₁ : Measure Gp'} [m₁.IsHaarMeasure]
    (hθ : MeasurePreserving θ m₁ m₀) (he : MeasurePreserving e m₀ m) :
    IsMatchingFactor D v.1 (Measure.map (s).symm (m₀.prod m₁)) (Measure.map sU m₀) ψ (f v.1) := by
  obtain ⟨hl, hr, hu⟩ := h.regular D q v p hs t m
  refine ⟨?_, hu, ?_⟩
  · intro w
    rcases (splitPlaceConjugatePair E F v.1 hs p hp).2.2 w.1 w.2 with hw | hw
    · rw [hw]
      exact hl
    · rw [hw]
      exact hr
  · intro a ha hreg y₀ hy₀ rD rU gU hgU
    exact h.matching D q v p hs t m hθ he ha hreg hy₀ rD rU gU hgU

omit [FiniteDimensional E A] in
theorem IsSplitChartPair.combine (h : IsSplitChartPair D q v p hs t m (φ v.1) f b) :
    IsSplitChartPair D q v p hs t m (combineDivisionTests φ) f b := by
  refine ⟨?_, ?_, h.2.2⟩
  · rw [show combineDivisionTests φ p = φ v.1 p from combineDivisionTests_apply φ v.1 ⟨p, hp⟩]
    exact h.1
  · rw [show combineDivisionTests φ (conjFinitePlace E p) = φ v.1 (conjFinitePlace E p) from
        combineDivisionTests_apply φ v.1 ⟨_, conjPlace_liesOver_of_liesOver v.1 p⟩]
    exact h.2.1

end Split

section Nonsplit
open ClozelPadicPlace
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension
attribute [local instance] subgroupBorelSpace'
variable (v : Global.FinitePlace E)
  (hv : ¬ IsSplitPlace E F v) (hqs : IsQuasiSplitAt D.toSecondKindInvolution n v)

set_option hygiene false in
local notation "GLw" => GeneralLinear n (FiniteCompletion F (placeAbove F v).1)
set_option hygiene false in
local notation "Jv" => quasiSplitInvolution n (nonsplitConj v hv) (nonsplitConj_involutive v hv)
set_option hygiene false in
local notation "eD" => nonsplitPlaceUnitsEquiv D v hv hqs
set_option hygiene false in
local notation "eU" => nonsplitPlaceUnitaryEquiv D v hv hqs
variable [MeasurableSpace GLw] [BorelSpace GLw]
  {μG : Measure GLw} [μG.IsHaarMeasure] {μU : Measure (Jv).unitary} [μU.IsHaarMeasure]

theorem IsNonsplitChartPair.matchingFactor {b : SchwartzBruhat GLw} {g : SchwartzBruhat (Jv).unitary}
    (h : IsNonsplitChartPair D v hv hqs ψ f b g)
    (hA : ClozelPadicPlace.IsAssociated (Jv) μG μU b g) :
    IsMatchingFactor D v (Measure.map eD μG) (Measure.map eU μU) ψ (f v) := by
  obtain ⟨hd, hu⟩ := h.regular D v hv hqs
  refine ⟨?_, hu, ?_⟩
  · intro w
    rw [eq_placeAbove_of_nonsplit v hv w]
    exact hd
  · intro a ha hr y₀ hy₀ rD rU gU hgU
    exact h.matching D v hv hqs hA _ (liesOver_under v) ha hr hy₀ rD rU gU hgU

end Nonsplit
end Langlands.Shimura.HarrisClozel
