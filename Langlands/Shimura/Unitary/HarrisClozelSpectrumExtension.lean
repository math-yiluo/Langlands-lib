import Langlands.Shimura.Unitary.HarrisClozelSpectrumMatching

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

open NumberField MeasureTheory Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.Hecke Langlands.Automorphic
open FiniteAlgebraUnits.PlaceChart Langlands.Unramified Langlands.Correspondence
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel
open KottwitzLocal KottwitzUnramified UnitaryFundamentalLemma LevelHecke CentralSimpleUnitaryData FiniteUnitary
variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [DivisionRing A]
  [Algebra E A] [Algebra F A] [IsScalarTower E F A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [FiniteDimensional F A] [FiniteDimensional E A] [Algebra.IsCentral F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [Algebra ℚ (Adeles E)]
  {r : ℕ} {D : CentralSimpleUnitaryData E F A (r + 1)}

open Langlands.Automorphic.Unramified.WeakInduction Langlands.TraceFormula

variable {t : Finset (Global.FinitePlace ℚ)}
  {J : ∀ w : Global.FinitePlace F,
    OpenSubgroup (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w))}
  {hJ : ∀ w, IsCompact (J w : Set (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w)))}
  {K : ∀ q : Global.FinitePlace ℚ,
    OpenSubgroup (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr q))}
  {hK : ∀ q, IsCompact (K q : Set (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr q)))}
  {mD : ∀ w : Global.FinitePlace F,
    Measure (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w))}
  [∀ w, (mD w).IsHaarMeasure]
  {mU : ∀ q : Global.FinitePlace ℚ,
    Measure (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr q))}
  [∀ q, (mU q).IsHaarMeasure]

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "Q" => AwayPlaces ℚ t
local notation "S" => numberFieldExceptionalPreimage (L := F) t
local notation "W" => AwayPlaces F S
attribute [local instance] placeGroupPoints_totallyDisconnectedSpace
variable {hG : IsConnectedReductive (divisionGroup (E := F) (A := A))}
  {hG₀ : IsConnectedReductive D.rationalUnitaryGroupScheme}
  {μinf : Measure (InfiniteAdelicGroupPoints F (divisionGroup (E := F) (A := A)))}
  {νinf : Measure (InfiniteAdelicGroupPoints ℚ D.rationalUnitaryGroupScheme)}
  (B : TraceSpectrum hG J hJ mD μinf (numberFieldExceptionalPreimage (L := F) t))
  (R : TraceSpectrum hG₀ K hK mU νinf t)
variable {B R}
  (M : TraceChartMaps D t J hJ K hK mD mU) (X : SpectrumTest B) (Y : SpectrumTest R)
  (c : ∀ q : AwayPlaces ℚ t, TraceCharts D q.1)
  (a : ∀ q : AwayPlaces ℚ t, PrimeTests F r q.1)

open Langlands.HarmonicAnalysis Langlands.QuotientIntegration Langlands.JacquetLanglands
open Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
namespace TraceChartMaps
open Langlands.ClassFieldTheory.Global Langlands.BaseChange
open scoped TensorProduct PlaceFactor

variable [IsCMField F]
  (d : ∀ v : Global.FinitePlace E, Measure (v.adicCompletion E ⊗[E] A)ˣ)
  (u : ∀ v : Global.FinitePlace E, Measure (D.involution.baseChange (v.adicCompletion E)).unitary)
  (f : ∀ v : Global.FinitePlace E, (D.involution.baseChange (v.adicCompletion E)).unitary → ℂ)
  (q : Global.FinitePlace ℚ) (v : FinitePlacesAbove E q)
  (p : Global.FinitePlace F) [hp : p.asIdeal.LiesOver v.1.asIdeal]
  (hs : IsSplitPlace E F v.1)
  {Δ : Type} [DivisionRing Δ] [Algebra (FiniteCompletion F p) Δ]
  (tp : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p] Δ)
  [TopologicalSpace Δ] [IsModuleTopology (FiniteCompletion F p) Δ] [IsTopologicalGroup Δˣ]

private local instance : MeasurableSpace Δˣ := borel _
private local instance : BorelSpace Δˣ := ⟨rfl⟩

variable (μp : Measure Δˣ) [μp.IsHaarMeasure] (ψ : Fin 2 → SchwartzBruhat Δˣ)

/-- The factorwise matching and the distinguished split pair required on the original support. -/
def ExceptionalMatching (φ : ∀ w : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr w) → ℂ)
    (t : Finset (Global.FinitePlace ℚ)) : Prop :=
  IsMatchingFiniteFamily D d u t φ f ∧ IsSplitChartPair D q v p hs tp μp φ f ψ

omit [IsCMField F] in
theorem upperTests_above (hq : q ∈ t) (w : FinitePlacesAbove F v.1) :
    M.upperTests X c a w.1 = X.fin w.1 := by
  apply M.upperTests_old
  rw [inr_mem_divisionTestPlaces, finitePlacesAbove_under v.1 w, finitePlacesAbove_under q v]
  exact hq

theorem exceptionalMatching_upperTests (hq : q ∈ t)
    (h : ExceptionalMatching d u f q v p hs tp μp ψ (fun w => X.fin w) t) :
    ExceptionalMatching d u f q v p hs tp μp ψ (fun w => M.upperTests X c a w) t := by
  refine ⟨⟨fun w _ => ⟨(M.upperTests X c a w).locallyConstant,
    (M.upperTests X c a w).hasCompactSupport⟩, h.1.2.1, ?_⟩, ?_, ?_, h.2.2.2⟩
  · intro l hl z b hb hr
    have he : finiteDivisionProduct z.1 (fun w => M.upperTests X c a w) =
        finiteDivisionProduct z.1 (fun w => X.fin w) := by
      funext y
      apply Finset.prod_congr rfl
      intro w _
      dsimp only
      rw [M.upperTests_above X c a l z hl w]
    rw [he]
    intro y₀ hy₀ rD rU gU hgU
    exact h.1.2.2 l hl z b hb hr hy₀ rD rU gU hgU
  · dsimp only
    rw [show M.upperTests X c a p = X.fin p from M.upperTests_above X c a q v hq ⟨p, hp⟩]
    exact h.2.1
  · dsimp only
    rw [show M.upperTests X c a (conjFinitePlace E p) = X.fin (conjFinitePlace E p) from
      M.upperTests_above X c a q v hq ⟨_, conjPlace_liesOver_of_liesOver v.1 p⟩]
    exact h.2.2.1

end TraceChartMaps
end Langlands.Shimura.HarrisClozel
