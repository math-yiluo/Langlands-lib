import Langlands.Shimura.Unitary.HarrisClozelSignatureComparison
import Langlands.Shimura.Unitary.HarrisClozelSplitPair
/-! # A common trace identity for factored tests with a split exceptional pair -/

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
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [Algebra ℚ (Adeles E)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

open Langlands.Global.AdelicFunctoriality HarrisClozelArchimedeanTests
open scoped Classical PlaceFactor
attribute [local instance] complexGroup_borelSpace subgroupBorelSpace' subgroupSecondCountable'
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] complexGroup_locallyCompactSpace complexGroup_secondCountableTopology

set_option hygiene false in
local notation "GQ" => divisionRationalGroup D
set_option hygiene false in
local notation "G₀" => D.rationalUnitaryGroupScheme
set_option hygiene false in
local notation "Gℝ" => (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).unitary
set_option hygiene false in
local notation "Jdef" => {i : E →+* ℝ // i ≠ C.distinguished}
set_option hygiene false in
local notation "Kc" => harrisFactorComplement n (I := E →+* ℝ) C.distinguished

private local instance : Fintype (E →+* ℝ) := Fintype.ofFinite _

variable (μG : (E →+* ℝ) → Measure (ComplexGroup n))
  (μU : Measure (noncompactInvolution n).unitary)
  (ν : Jdef → Measure (compactInvolution n).unitary)

set_option hygiene false in
local notation "Gd" => divisionGroup (E := F) (A := A)
set_option hygiene false in
local notation "AG" => AdelicGroupPoints F Gd
set_option hygiene false in
local notation "H₀" => AdelicGroupPoints ℚ G₀
set_option hygiene false in
local notation "Γ₀" => rationalNormOneSubgroup ℚ G₀

variable [IsCMField F] [FiniteDimensional E A]
  [∀ τ, (μG τ).IsHaarMeasure]
  [μU.IsHaarMeasure]
  [∀ i, (ν i).IsHaarMeasure]
  [MeasurableSpace Kc] [BorelSpace Kc]
  {m : Global.FinitePlace ℚ → ℕ} (σ : ∀ q, Fin (m q) ≃ FinitePlacesAbove E q)

open Langlands.HarmonicAnalysis

variable (mD : ∀ v : Global.FinitePlace E, Measure (v.adicCompletion E ⊗[E] A)ˣ)
  (mU : ∀ v : Global.FinitePlace E, Measure (D.involution.baseChange (v.adicCompletion E)).unitary)

/-- The factorwise test conditions used at the selected finite primes. -/
def IsMatchingFiniteFamily (t : Finset (Global.FinitePlace ℚ))
    (φ : ∀ w : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr w) → ℂ)
    (f : ∀ v : Global.FinitePlace E, (D.involution.baseChange (v.adicCompletion E)).unitary → ℂ) : Prop :=
  (∀ w : Global.FinitePlace F, (.inr w : Place F) ∈ divisionTestPlaces E F t →
    IsLocallyConstant (φ w) ∧ HasCompactSupport (φ w)) ∧
  (∀ q ∈ t, ∀ v : FinitePlacesAbove E q, IsLocallyConstant (f v.1) ∧ HasCompactSupport (f v.1)) ∧
  ∀ q ∈ t, IsMatchingAbove D q mD mU φ f

variable [∀ v, (mD v).IsHaarMeasure] [∀ v, (mU v).IsHaarMeasure]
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

/-- With one exceptional split pair, the trace identity holds for all matching
finite families and signature tests with the same nonzero multiplier. -/
theorem exists_split_trace_multiplier (hG : IsConnectedReductive Gd)
    (hG₀ : IsConnectedReductive G₀) (hΦ : IsCMSection E F Φ)
    (hn : 3 ≤ n ∨ ∃ ρ, ρ ≠ C.distinguished)
    (hqs : ∀ w : Global.FinitePlace E, ¬ IsSplitPlace E F w →
      IsQuasiSplitAt D.toSecondKindInvolution n w)
    (t : Finset (Global.FinitePlace ℚ)) (ht : divisionBadPlaces D ⊆ Finset.univ.disjSum t)
    (U : ∀ w, Subgroup (PlaceGroupPoints F Gd w)) (hU : IsUniformlyIntegral F Gd U)
    (hu : ∀ x : AG, ∀ᶠ w : Global.FinitePlace F in cofinite, atPlace F Gd (.inr w) x ∈ U (.inr w))
    (ho : ∀ w : Global.FinitePlace F, (.inr w : Place F) ∉ divisionTestPlaces E F t →
      IsOpen (U (.inr w) : Set (PlaceGroupPoints F Gd (.inr w))) ∧
      IsCompact (U (.inr w) : Set (PlaceGroupPoints F Gd (.inr w))))
    (hcomp : HasCompatibleDivisionLevels D t U (divisionGoodLevels D))
    (hq : q ∈ t) (μD : Measure Δˣ) [μD.IsHaarMeasure]
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Δˣ V) (hρ : IsAdmissible ρ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ξK : Representation ℂ Gℝ W}
    {ξ : HarrisUnitaryLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ W}
    {κ : (E →+* ℝ) → Fin n → ℤ} {hξ : IsHarrisUnitaryDifferential ξK ξ}
    (tests : HarrisClozelArchimedeanTests κ hξ μG μU ν)
    (φ : ∀ w : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr w) → ℂ)
    (f : ∀ v : Global.FinitePlace E, (D.involution.baseChange (v.adicCompletion E)).unitary → ℂ)
    (_hmatch : IsMatchingFiniteFamily D mD mU t φ f)
    (test : SplitDivisionExceptionalTests (FiniteCompletion F p) Δ μD ρ hρ),
    IsSplitChartPair D q (σ q i) p hs tp μD φ f test.factors →
    let ψ := restrictedTest F (divisionTestPlaces E F t) (signatureDivisionTests D C tests hΦ φ) U
    let g := restrictedTest ℚ (Finset.univ.disjSum t)
      (signatureUnitaryTests D C tests (fun r => finiteUnitaryProduct D r (σ r) f)) (unitaryGoodLevels D)
    IsAdelicTestFunction F Gd ψ ∧ IsAdelicTestFunction ℚ G₀ g ∧
    ∃ (hψ : Integrable ψ (Measure.haar : Measure AG)) (hg : Integrable g (Measure.haar : Measure H₀)),
      operatorTrace (divisionCanonicalTwistedIntegratedAction D (isDivision_of_divisionRing D) hG ψ hψ) =
        c * operatorTrace (canonicalIntegratedAction ℚ G₀ hG₀ g hg) := by
  have hfin := fun r => finiteProducts_matching D r (σ r) mD mU hG hG₀
  obtain ⟨c, hc, h⟩ := exists_signature_trace_multiplier D C μG μU ν σ hG hG₀ hΦ hn hqs t ht
    U hU hu ho hcomp (fun r => finiteDivisionMeasure D r (σ r) mD) (fun r _ => (hfin r).1)
    (fun r => finiteUnitaryMeasure D r (σ r) mU) (fun r _ => (hfin r).2.1)
  refine ⟨c, hc, ?_⟩
  intro W _ _ _ ξK ξ κ hξ tests φ f hmatch test hpair ψ g
  let φS := signatureDivisionTests D C tests hΦ φ
  let f' := fun r => finiteUnitaryProduct D r (σ r) f
  let fT := signatureUnitaryTests D C tests f'
  have hψ := restrictedTest_factorization F (divisionTestPlaces E F t) φS U
  have hg := restrictedTest_factorization ℚ (Finset.univ.disjSum t) fT (unitaryGoodLevels D)
  obtain ⟨hsupp, hreg⟩ := regularSupport_of_splitChartPair D q p tp μD (f := f) hG₀ (σ q) i hs
    ρ hρ test t hq φS U ψ hψ fT (unitaryGoodLevels D) g hg rfl hpair
  exact h tests φ f' hmatch.1
    (fun r hr => finiteUnitaryProduct_regular D r (σ r) f (hmatch.2.1 r hr))
    (fun r hr => (hfin r).2.2 φ f (hmatch.2.2 r hr)) p tp hsupp hreg

end Langlands.Shimura.HarrisClozel
