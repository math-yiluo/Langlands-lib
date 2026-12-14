import Langlands.Shimura.Unitary.HarrisClozelSpectrumIdentity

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

open Langlands.HarmonicAnalysis Langlands.QuotientIntegration Langlands.JacquetLanglands
open Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
namespace TraceChartMaps
open Langlands.BaseChange Langlands.ClassFieldTheory.Global Langlands.Algebra
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.ClozelRealPlace
open Langlands.Analysis.OperatorIdeals Filter
open scoped TensorProduct CompactlySupported
variable
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ)

open Langlands.Global.AdelicFunctoriality HarrisClozelArchimedeanTests
open scoped Classical PlaceFactor
attribute [local instance] complexGroup_borelSpace subgroupBorelSpace' subgroupSecondCountable'
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] complexGroup_locallyCompactSpace complexGroup_secondCountableTopology

set_option hygiene false in
local notation "GQ" => divisionRationalGroup D
set_option hygiene false in
local notation "Gℝ" => (harrisArchimedeanInvolution (r + 1) (E →+* ℝ) C.distinguished).unitary
set_option hygiene false in
local notation "Jdef" => {i : E →+* ℝ // i ≠ C.distinguished}
set_option hygiene false in
local notation "Kc" => harrisFactorComplement (r + 1) (I := E →+* ℝ) C.distinguished

private local instance : Fintype (E →+* ℝ) := Fintype.ofFinite _

variable (μG : (E →+* ℝ) → Measure (ComplexGroup (r + 1)))
  (μU : Measure (noncompactInvolution (r + 1)).unitary)
  (ν : Jdef → Measure (compactInvolution (r + 1)).unitary)
set_option hygiene false in
local notation "AG" => AdelicGroupPoints F Gd
variable [IsCMField F]
  [∀ τ, (μG τ).IsHaarMeasure]
  [μU.IsHaarMeasure]
  [∀ i, (ν i).IsHaarMeasure]
  [MeasurableSpace Kc] [BorelSpace Kc]
  {m : Global.FinitePlace ℚ → ℕ} (σ : ∀ q, Fin (m q) ≃ FinitePlacesAbove E q)

variable {V₂ : Type} [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
  {ξK : Representation ℂ Gℝ V₂}
  {ξ : HarrisUnitaryLieAlgebra (r + 1) (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V₂}
  {κ : (E →+* ℝ) → Fin (r + 1) → ℤ} {hξ : IsHarrisUnitaryDifferential ξK ξ}
  (tests : HarrisClozelArchimedeanTests κ hξ μG μU ν) (hΦ : IsCMSection E F Φ)

/-- The selected spectral tests use the given archimedean pair. -/
def HasSignatureTests : Prop :=
  infiniteProductTest F (signatureDivisionTests D C tests hΦ (fun w => X.fin w)) = X.inf ∧
  infiniteProductTest ℚ (signatureUnitaryTests D C tests (fun q => Y.fin q)) = Y.inf

variable (d : ∀ v : Global.FinitePlace E, Measure (v.adicCompletion E ⊗[E] A)ˣ)
  (u : ∀ v : Global.FinitePlace E, Measure (D.involution.baseChange (v.adicCompletion E)).unitary)

variable [∀ v, (d v).IsHaarMeasure] [∀ v, (u v).IsHaarMeasure]
  (q : Global.FinitePlace ℚ) (i : Fin (m q))
  (p : Global.FinitePlace F) [hp : p.asIdeal.LiesOver (σ q i).1.asIdeal]
  (hs : IsSplitPlace E F (σ q i).1)
  {Δ : Type} [DivisionRing Δ] [Algebra (FiniteCompletion F p) Δ]
  [FiniteDimensional (FiniteCompletion F p) Δ] [Algebra.IsCentral (FiniteCompletion F p) Δ]
  (tp : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p] Δ)
  [TopologicalSpace Δ] [IsModuleTopology (FiniteCompletion F p) Δ] [IsTopologicalGroup Δˣ]
  [T2Space Δˣ] [LocallyCompactSpace Δˣ] [TotallyDisconnectedSpace Δˣ]

private local instance : MeasurableSpace Δˣ := borel _
private local instance : BorelSpace Δˣ := ⟨rfl⟩
private local instance : BorelSpace Δˣ := ⟨rfl⟩

/-- The factorwise matching on the exceptional set and the archimedean pair give
one nonzero multiplier for all tuples on each fixed enlargement. -/
theorem comparison_of_matching [∀ q, (mU q).IsMulRightInvariant]
    (hn : 3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished)
    (hqs : ∀ w : Global.FinitePlace E, ¬ IsSplitPlace E F w →
      IsQuasiSplitAt D.toSecondKindInvolution (r + 1) w)
    (ht : divisionBadPlaces D ⊆ Finset.univ.disjSum t)
    (U : ∀ w, Subgroup (PlaceGroupPoints F Gd w)) (hU : IsUniformlyIntegral F Gd U)
    (hu : ∀ x : AG, ∀ᶠ w : Global.FinitePlace F in cofinite, atPlace F Gd (.inr w) x ∈ U (.inr w))
    (hcomp : HasCompatibleDivisionLevels D t U (divisionGoodLevels D))
    (hj : ∀ w : W, (J w.1).toSubgroup = U (.inr w.1))
    (hk : ∀ l : Q, (K l.1).toSubgroup = unitaryGoodLevels D (.inr l.1))
    (hq : q ∈ t) (μD : Measure Δˣ) [μD.IsHaarMeasure]
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Δˣ V) (hρ : IsAdmissible ρ)
    (test : SplitDivisionExceptionalTests (FiniteCompletion F p) Δ μD ρ hρ)
    (f : ∀ v : Global.FinitePlace E, (D.involution.baseChange (v.adicCompletion E)).unitary → ℂ)
    (hf : ∀ l ∈ t, ⇑(Y.fin l) = finiteUnitaryProduct D l (σ l) f)
    (hmatch : ExceptionalMatching d u f q (σ q i) p hs tp μD test.factors (fun w => X.fin w) t)
    (hpair : IsCanonicalPair X Y) (hinf : HasSignatureTests X Y C μG μU ν tests hΦ) :
    M.Comparison X Y := by
  intro c T
  have ho : ∀ w : Global.FinitePlace F, (.inr w : Place F) ∉ divisionTestPlaces E F t →
      IsOpen (U (.inr w) : Set (PlaceGroupPoints F Gd (.inr w))) ∧
      IsCompact (U (.inr w) : Set (PlaceGroupPoints F Gd (.inr w))) := by
    intro w hw
    rw [divisionTestPlaces_eq_preimage, Finset.inr_mem_disjSum] at hw
    rw [← show (J w).toSubgroup = U (.inr w) from hj ⟨w, hw⟩]
    exact ⟨(J w).isOpen, hJ w⟩
  let L := t ∪ T.map (Function.Embedding.subtype _)
  obtain ⟨b, hb, he⟩ := exists_extended_trace_multiplier D C μG μU ν σ
    (fun l => levelPointHaar ℚ GQ (divisionGoodLevels D) (.inr l)) mU d u q i p hs tp
    hG hG₀ hΦ hn hqs t ht U hU hu ho hcomp L Finset.subset_union_left
    (fun l _ _ => levelPointHaar_isHaar ℚ GQ _ _) (fun l _ _ => inferInstance) hq μD ρ hρ
  refine ⟨b, hb, fun a => ?_⟩
  have hm := M.exceptionalMatching_upperTests X c a d u f q (σ q i) p hs tp μD test.factors hq hmatch
  obtain ⟨hφ, hg, hi, hj', eq⟩ := he tests (fun w => M.upperTests X c a w) f hm.1
    (fun l => M.lowerTests Y c a l) (M.matchingExtension X Y c a σ f hf L) test hm.2
  refine M.hasTrace_of_comparison X Y c a T hpair b _ _ ?_ ?_ hφ hg hi hj' eq
  · exact M.upper_restrictedTest X c a T U hj _ (fun _ => rfl) hinf.1
  · exact M.lower_restrictedTest Y c a T hk _ (fun _ => rfl) hinf.2

end TraceChartMaps
end Langlands.Shimura.HarrisClozel
