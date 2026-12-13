import Langlands.Shimura.Unitary.HarrisClozelFiniteProducts
import Langlands.Shimura.Unitary.HarrisClozelSplitChartMatching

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
namespace Langlands.Shimura.HarrisClozel
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Shimura.AlgebraInvolution
open scoped CategoryTheory.MonObj TensorProduct

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
set_option hygiene false in
local notation "Gd" => divisionGroup (E := F) (A := A)
open Langlands.Global.AdelicFunctoriality Langlands.Shimura.KottwitzLocal Langlands.HarmonicAnalysis
open scoped PlaceFactor

variable [FiniteDimensional E A] [IsCMField F] (q : Langlands.Global.FinitePlace ℚ)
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
  (φ : ∀ w : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr w) → ℂ)
  (f : ∀ u : Global.FinitePlace E, (D.involution.baseChange (u.adicCompletion E)).unitary → ℂ)

/-- The two CM components and the unitary component arise from a single pair of
Schwartz–Bruhat functions in the division chart. -/
def IsSplitChartPair (ψ : Fin 2 → SchwartzBruhat Δˣ) : Prop :=
  (∀ x, φ p x = ψ 0 (e x)) ∧
  (∀ x, φ (conjFinitePlace E p) x = ψ 1 (e (θ x))) ∧
  f v.1 = splitChartConvolution D q v p hs t m ψ

variable {φ f} {ψ : Fin 2 → SchwartzBruhat Δˣ}

omit [FiniteDimensional E A] in
theorem IsSplitChartPair.regular (h : IsSplitChartPair D q v p hs t m φ f ψ) :
    (IsLocallyConstant (φ p) ∧ HasCompactSupport (φ p)) ∧
    (IsLocallyConstant (φ (conjFinitePlace E p)) ∧ HasCompactSupport (φ (conjFinitePlace E p))) ∧
    (IsLocallyConstant (f v.1) ∧ HasCompactSupport (f v.1)) := by
  rw [funext h.1, funext h.2.1, h.2.2]
  exact ⟨⟨(ψ 0).locallyConstant.comp_continuous (e).continuous,
      (ψ 0).hasCompactSupport.comp_homeomorph (e).toHomeomorph⟩,
    ⟨(ψ 1).locallyConstant.comp_continuous ((θ).trans e).continuous,
      (ψ 1).hasCompactSupport.comp_homeomorph ((θ).trans e).toHomeomorph⟩,
    ⟨(convolutionProduct m ψ).locallyConstant.comp_continuous ((sU).symm.trans e).continuous,
      (convolutionProduct m ψ).hasCompactSupport.comp_homeomorph ((sU).symm.trans e).toHomeomorph⟩⟩

/-- Stable matching for the actual CM product and unitary function. -/
theorem IsSplitChartPair.matching (h : IsSplitChartPair D q v p hs t m φ f ψ)
    {m₀ : Measure Gp} [m₀.IsHaarMeasure] {m₁ : Measure Gp'} [m₁.IsHaarMeasure]
    (hθ : MeasurePreserving θ m₁ m₀) (he : MeasurePreserving e m₀ m)
    {a : Aˣ} (ha : a ∈ D.involution.unitary) (hr : IsRegular F A a) :
    IsPlaceFactorStableMatching D ha hr q v
      (Measure.map (s).symm (m₀.prod m₁)) (Measure.map sU m₀) (finiteDivisionProduct v.1 φ) (f v.1) := by
  have hh : finiteDivisionProduct v.1 φ = splitChartProduct D q v p hs t ψ := by
    funext y
    rw [finiteDivisionProduct_split v.1 φ p hs, h.1, h.2.1]
    rfl
  rw [hh, h.2.2]
  intro y₀ hy₀ rD rU gU hgU
  exact isPlaceFactorStableMatching_splitChart D q v p hs t ha hr hθ he ψ hy₀ rD rU gU hgU

section Support
open scoped Classical
open FiniteUnitary
set_option hygiene false in
local notation "G₀" => D.rationalUnitaryGroupScheme
set_option hygiene false in
local notation "Γ₀" => rationalNormOneSubgroup ℚ G₀

variable [FiniteDimensional (FiniteCompletion F p) Δ] [Algebra.IsCentral (FiniteCompletion F p) Δ]
  [T2Space Δˣ] [LocallyCompactSpace Δˣ] [TotallyDisconnectedSpace Δˣ]

/-- A single exceptional factor suffices for both global regularity conditions.
Only the finite components at the chosen prime enter the argument. -/
theorem regularSupport_of_splitChartPair (hG₀ : IsConnectedReductive G₀)
    {k : ℕ} (σ : Fin k ≃ FinitePlacesAbove E q) (i : Fin k)
    [hi : p.asIdeal.LiesOver (σ i).1.asIdeal] (hiS : FiniteUnitary.IsSplitPlace E F (σ i).1)
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Δˣ V) (hρ : IsAdmissible ρ)
    (test : SplitDivisionExceptionalTests (FiniteCompletion F p) Δ m ρ hρ)
    (T : Finset (Global.FinitePlace ℚ)) (hq : q ∈ T)
    (φS : ∀ j, PlaceGroupPoints F Gd j → ℂ) (U : ∀ j, Subgroup (PlaceGroupPoints F Gd j))
    (Φ : AdelicGroupPoints F Gd → ℂ) (hΦ : IsAdelicFactorization F (divisionTestPlaces E F T) φS U Φ)
    (fT : ∀ j, PlaceGroupPoints ℚ G₀ j → ℂ) (W : ∀ j, Subgroup (PlaceGroupPoints ℚ G₀ j))
    (g : AdelicGroupPoints ℚ G₀ → ℂ) (hg : IsAdelicFactorization ℚ (Finset.univ.disjSum T) fT W g)
    (hf : fT (.inr q) = finiteUnitaryProduct D q σ f)
    (h : IsSplitChartPair D q (σ i) p hiS t m (fun w => φS (.inr w)) f test.factors) :
    HasRegularTwistedNormSupport D p t Φ ∧
      ∀ z : Γ₀, IsUnitaryContributingPoint D hG₀ g z →
        IsRegular F A ((rationalNormOneEquiv D z).val : Aˣ) := by
  have hmem : ∀ w : FinitePlacesAbove F (σ i).1, (.inr w.1 : Place F) ∈ divisionTestPlaces E F T := by
    intro w
    rw [inr_mem_divisionTestPlaces, finitePlacesAbove_under (σ i).1 w, finitePlacesAbove_under q (σ i)]
    exact hq
  let _ : DecidableEq (Fin k) := fun a b => Classical.propDecidable (a = b)
  refine SplitDivisionExceptionalTests.regularSupport_pair D hG₀ q σ i p hiS t m ρ hρ test
    (hmem ⟨p, hi⟩) (hmem ⟨_, conjPlace_liesOver_of_liesOver (σ i).1 p⟩) φS U Φ hΦ h.1 h.2.1
    (Finset.inr_mem_disjSum.mpr hq) fT W g hg
    (fun y => ∏ j ∈ Finset.univ.erase i, f (σ j).1 (placeFactorsUnitaryEquiv D q σ y j)) ?_
  intro y
  rw [hf, finiteUnitaryProduct, primeProductTest_eq_mul _ _ i, h.2.2]
  rfl

end Support
end Langlands.Shimura.HarrisClozel
