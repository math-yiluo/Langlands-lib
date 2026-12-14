import Langlands.Shimura.Unitary.HarrisClozelExceptionalComparison
import Langlands.Shimura.Unitary.HarrisClozelSplitRegularSupport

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

variable (aD : ∀ r : Global.FinitePlace ℚ, Measure (PlaceGroupPoints ℚ GQ (.inr r)))
  (aU : ∀ r : Global.FinitePlace ℚ, Measure (PlaceGroupPoints ℚ G₀ (.inr r)))

/-- On extending the selected primes from `t` to `T`, retain the old unitary products
on `t` and require matching of functions on the rational local groups at the new primes. -/
def IsMatchingExtension (t T : Finset (Global.FinitePlace ℚ))
    (φ : ∀ w : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr w) → ℂ)
    (f : ∀ v : Global.FinitePlace E, (D.involution.baseChange (v.adicCompletion E)).unitary → ℂ)
    (u : ∀ r : Global.FinitePlace ℚ, PlaceGroupPoints ℚ G₀ (.inr r) → ℂ) : Prop :=
  (∀ r ∈ t, u r = finiteUnitaryProduct D r (σ r) f) ∧
  (∀ w : Global.FinitePlace F, (.inr w : Place F) ∈ divisionTestPlaces E F T →
    (.inr w : Place F) ∉ divisionTestPlaces E F t → IsLocallyConstant (φ w) ∧ HasCompactSupport (φ w)) ∧
  ∀ r ∈ T, r ∉ t → (IsLocallyConstant (u r) ∧ HasCompactSupport (u r)) ∧
    IsMatchingAt D (.inr r) (aD r) (aU r)
      (fun y => ∏ j, finiteDivisionProduct (σ r j).1 φ (placeFactorsFinEquiv D r (σ r) y j)) (u r)

variable (mD : ∀ v : Global.FinitePlace E, Measure (v.adicCompletion E ⊗[E] A)ˣ)
  (mU : ∀ v : Global.FinitePlace E, Measure (D.involution.baseChange (v.adicCompletion E)).unitary)

section General
variable [∀ v, (mD v).IsHaarMeasure] [∀ v, (mU v).IsHaarMeasure]
  (q : Global.FinitePlace ℚ) (i : Fin (m q))
  (p : Global.FinitePlace F) [hp : p.asIdeal.LiesOver (σ q i).1.asIdeal]
  (hs : IsSplitPlace E F (σ q i).1)
  {Δ : Type} [Ring Δ] [IsSimpleRing Δ] [Algebra (FiniteCompletion F p) Δ]
  [FiniteDimensional (FiniteCompletion F p) Δ] [Algebra.IsCentral (FiniteCompletion F p) Δ]
  (tp : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p] Δ)
/-- The nonzero trace multiplier can be chosen before the tests on an enlarged
set of primes. Only the original set needs matching one factor at a time. -/
theorem exists_regular_trace_multiplier (hG : IsConnectedReductive Gd)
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
    (T : Finset (Global.FinitePlace ℚ)) (htT : t ⊆ T)
    (haD : ∀ r ∈ T, r ∉ t → (aD r).IsHaarMeasure) (haU : ∀ r ∈ T, r ∉ t → (aU r).IsHaarMeasure)
    (hq : q ∈ t) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ξK : Representation ℂ Gℝ W}
    {ξ : HarrisUnitaryLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ W}
    {κ : (E →+* ℝ) → Fin n → ℤ} {hξ : IsHarrisUnitaryDifferential ξK ξ}
    (tests : HarrisClozelArchimedeanTests κ hξ μG μU ν)
    (φ : ∀ w : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr w) → ℂ)
    (f : ∀ v : Global.FinitePlace E, (D.involution.baseChange (v.adicCompletion E)).unitary → ℂ)
    (_hmatch : IsMatchingFiniteFamily D mD mU t φ f)
    (u : ∀ r : Global.FinitePlace ℚ, PlaceGroupPoints ℚ G₀ (.inr r) → ℂ)
    (_hext : IsMatchingExtension D σ aD aU t T φ f u),
    HasSplitRegularSupport D q (σ q i) p hs tp φ f →
    let ψ := restrictedTest F (divisionTestPlaces E F T) (signatureDivisionTests D C tests hΦ φ) U
    let g := restrictedTest ℚ (Finset.univ.disjSum T) (signatureUnitaryTests D C tests u) (unitaryGoodLevels D)
    IsAdelicTestFunction F Gd ψ ∧ IsAdelicTestFunction ℚ G₀ g ∧
    ∃ (hψ : Integrable ψ (Measure.haar : Measure AG)) (hg : Integrable g (Measure.haar : Measure H₀)),
      operatorTrace (divisionCanonicalTwistedIntegratedAction D (isDivision_of_divisionRing D) hG ψ hψ) =
        c * operatorTrace (canonicalIntegratedAction ℚ G₀ hG₀ g hg) := by
  have hfin := fun r => finiteProducts_matching D r (σ r) mD mU hG hG₀
  let bD := fun r => if r ∈ t then finiteDivisionMeasure D r (σ r) mD else aD r
  let bU := fun r => if r ∈ t then finiteUnitaryMeasure D r (σ r) mU else aU r
  have hbD : ∀ r ∈ T, (bD r).IsHaarMeasure := by
    intro r hr
    unfold bD
    split
    · exact (hfin r).1
    · exact haD r hr ‹_›
  have hbU : ∀ r ∈ T, (bU r).IsHaarMeasure := by
    intro r hr
    unfold bU
    split
    · exact (hfin r).2.1
    · exact haU r hr ‹_›
  have hT : divisionBadPlaces D ⊆ Finset.univ.disjSum T := by
    rintro (w | r) h
    · exact Finset.inl_mem_disjSum.mpr (Finset.mem_univ _)
    · exact Finset.inr_mem_disjSum.mpr (htT (Finset.inr_mem_disjSum.mp (ht h)))
  have hS : ∀ w : Global.FinitePlace F, (.inr w : Place F) ∈ divisionTestPlaces E F t →
      (.inr w : Place F) ∈ divisionTestPlaces E F T := by
    intro w
    rw [inr_mem_divisionTestPlaces, inr_mem_divisionTestPlaces]
    exact fun hw => htT hw
  obtain ⟨c, hc, h⟩ := exists_signature_trace_multiplier D C μG μU ν σ hG hG₀ hΦ hn hqs T hT
    U hU hu (fun w hw => ho w (mt (hS w) hw)) (fun r hr => hcomp r (fun h => hr (htT h)))
    bD hbD bU hbU
  refine ⟨c, hc, ?_⟩
  intro W _ _ _ ξK ξ κ hξ tests φ f hmatch u hext hpair ψ g
  let φS := signatureDivisionTests D C tests hΦ φ
  let fT := signatureUnitaryTests D C tests u
  have hψ := restrictedTest_factorization F (divisionTestPlaces E F T) φS U
  have hg := restrictedTest_factorization ℚ (Finset.univ.disjSum T) fT (unitaryGoodLevels D)
  obtain ⟨hsupp, hreg⟩ := HasSplitRegularSupport.global D q p tp hG₀ (σ q) i hs (f := f)
    T (htT hq) φS U ψ hψ fT (unitaryGoodLevels D) g hg (hext.1 q hq) hpair
  refine h tests φ u ?_ ?_ ?_ p tp hsupp hreg
  · intro w hw
    by_cases hw' : (.inr w : Place F) ∈ divisionTestPlaces E F t
    · exact hmatch.1 w hw'
    · exact hext.2.1 w hw hw'
  · intro r hr
    by_cases hr' : r ∈ t
    · rw [hext.1 r hr']
      exact finiteUnitaryProduct_regular D r (σ r) f (hmatch.2.1 r hr')
    · exact (hext.2.2 r hr hr').1
  · intro r hr
    unfold bD bU
    by_cases hr' : r ∈ t
    · rw [ite_eq_left hr', ite_eq_left hr', hext.1 r hr']
      exact (hfin r).2.2 φ f (hmatch.2.2 r hr')
    · rw [ite_eq_right hr', ite_eq_right hr']
      exact (hext.2.2 r hr hr').2

end General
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

/-- The nonzero trace multiplier can be chosen before the tests on an enlarged
set of primes. Only the original set needs matching one factor at a time. -/
theorem exists_extended_trace_multiplier (hG : IsConnectedReductive Gd)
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
    (T : Finset (Global.FinitePlace ℚ)) (htT : t ⊆ T)
    (haD : ∀ r ∈ T, r ∉ t → (aD r).IsHaarMeasure) (haU : ∀ r ∈ T, r ∉ t → (aU r).IsHaarMeasure)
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
    (u : ∀ r : Global.FinitePlace ℚ, PlaceGroupPoints ℚ G₀ (.inr r) → ℂ)
    (_hext : IsMatchingExtension D σ aD aU t T φ f u)
    (test : SplitDivisionExceptionalTests (FiniteCompletion F p) Δ μD ρ hρ),
    IsSplitChartPair D q (σ q i) p hs tp μD φ f test.factors →
    let ψ := restrictedTest F (divisionTestPlaces E F T) (signatureDivisionTests D C tests hΦ φ) U
    let g := restrictedTest ℚ (Finset.univ.disjSum T) (signatureUnitaryTests D C tests u) (unitaryGoodLevels D)
    IsAdelicTestFunction F Gd ψ ∧ IsAdelicTestFunction ℚ G₀ g ∧
    ∃ (hψ : Integrable ψ (Measure.haar : Measure AG)) (hg : Integrable g (Measure.haar : Measure H₀)),
      operatorTrace (divisionCanonicalTwistedIntegratedAction D (isDivision_of_divisionRing D) hG ψ hψ) =
        c * operatorTrace (canonicalIntegratedAction ℚ G₀ hG₀ g hg) := by
  obtain ⟨c, hc, h⟩ := exists_regular_trace_multiplier D C μG μU ν σ aD aU mD mU q i p hs tp
    hG hG₀ hΦ hn hqs t ht U hU hu ho hcomp T htT haD haU hq
  refine ⟨c, hc, ?_⟩
  intro W _ _ _ ξK ξ κ hξ tests φ f hmatch u hext test hpair
  exact h tests φ f hmatch u hext
    (IsSplitChartPair.hasSplitRegularSupport D q (σ q i) p hs tp μD φ f ρ hρ test hpair)

end Langlands.Shimura.HarrisClozel
