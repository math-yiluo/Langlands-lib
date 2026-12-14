import Langlands.Shimura.Unitary.HarrisClozelRegroupLevels
import Langlands.Shimura.Unitary.HarrisClozelSignatureTests
import Langlands.Shimura.Unitary.HarrisClozelRestrictedTest
import Langlands.Shimura.Unitary.HarrisClozelSignatureHaar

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


section Measures
open _root_.AlgebraicGeometry
variable {G : GroupScheme (Spec (CommRingCat.of ℚ))}
  (μ₀ : Measure (PlaceGroupPoints ℚ G (.inl Rat.infinitePlace)))
  (m : ∀ q : Global.FinitePlace ℚ, Measure (PlaceGroupPoints ℚ G (.inr q)))

/-- Combine the measure at rational infinity with the measures at the finite primes. -/
def attachRealMeasure : ∀ v, Measure (PlaceGroupPoints ℚ G v)
  | .inl w => by
    have hw : w = Rat.infinitePlace := Subsingleton.elim _ _
    subst w
    exact μ₀
  | .inr q => m q

private theorem attachRealMeasure_haar {t : Finset (Global.FinitePlace ℚ)}
    (hμ : μ₀.IsHaarMeasure) (hm : ∀ q ∈ t, (m q).IsHaarMeasure) :
    ∀ v ∈ Finset.univ.disjSum t, (attachRealMeasure μ₀ m v).IsHaarMeasure := by
  rintro (w | q) hv
  · have hw : w = Rat.infinitePlace := Subsingleton.elim _ _
    subst w
    exact hμ
  · exact hm q (Finset.inr_mem_disjSum.mp hv)

private theorem test_integrable {H : GroupScheme (Spec (CommRingCat.of ℚ))}
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] {g : AdelicGroupPoints ℚ H → ℂ}
    (hg : IsAdelicTestFunction ℚ H g) : Integrable g (Measure.haar : Measure (AdelicGroupPoints ℚ H)) :=
  hg.1.1.integrable_of_hasCompactSupport hg.2.1

end Measures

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

/-- A common trace identity for the signature tests, given matching at the
selected finite primes and the two regularity conditions on the supports. -/
theorem exists_signature_trace_multiplier (hG : IsConnectedReductive Gd)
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
    (mD : ∀ q : Global.FinitePlace ℚ, Measure (PlaceGroupPoints ℚ GQ (.inr q)))
    (hmD : ∀ q ∈ t, (mD q).IsHaarMeasure)
    (mU : ∀ q : Global.FinitePlace ℚ, Measure (PlaceGroupPoints ℚ G₀ (.inr q)))
    (hmU : ∀ q ∈ t, (mU q).IsHaarMeasure) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ξK : Representation ℂ Gℝ W}
    {ξ : HarrisUnitaryLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ W}
    {κ : (E →+* ℝ) → Fin n → ℤ} {hξ : IsHarrisUnitaryDifferential ξK ξ}
    (tests : HarrisClozelArchimedeanTests κ hξ μG μU ν)
    (φ : ∀ w : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr w) → ℂ)
    (f : ∀ q : Global.FinitePlace ℚ, PlaceGroupPoints ℚ G₀ (.inr q) → ℂ)
    (_hφ : ∀ w : Global.FinitePlace F, (.inr w : Place F) ∈ divisionTestPlaces E F t →
      IsLocallyConstant (φ w) ∧ HasCompactSupport (φ w))
    (_hf : ∀ q ∈ t, IsLocallyConstant (f q) ∧ HasCompactSupport (f q))
    (_hmatch : ∀ q ∈ t, IsMatchingAt D (.inr q) (mD q) (mU q)
      (fun y => ∏ i, finiteDivisionProduct (σ q i).1 φ (placeFactorsFinEquiv D q (σ q) y i)) (f q))
    (p : Global.FinitePlace F) {Δ : Type} [Ring Δ] [IsSimpleRing Δ]
    [Algebra (FiniteCompletion F p) Δ] [FiniteDimensional (FiniteCompletion F p) Δ]
    [Algebra.IsCentral (FiniteCompletion F p) Δ]
    (tp : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p] Δ),
    let ψ := restrictedTest F (divisionTestPlaces E F t) (signatureDivisionTests D C tests hΦ φ) U
    let g := restrictedTest ℚ (Finset.univ.disjSum t) (signatureUnitaryTests D C tests f)
      (unitaryGoodLevels D)
    HasRegularTwistedNormSupport D p tp ψ →
    (∀ z : Γ₀, IsUnitaryContributingPoint D hG₀ g z →
      IsRegular F A ((rationalNormOneEquiv D z : D.involution.unitary) : Aˣ)) →
    IsAdelicTestFunction F Gd ψ ∧ IsAdelicTestFunction ℚ G₀ g ∧
    ∃ (hψ : Integrable ψ (Measure.haar : Measure AG)) (hg : Integrable g (Measure.haar : Measure H₀)),
      operatorTrace (divisionCanonicalTwistedIntegratedAction D (isDivision_of_divisionRing D) hG ψ hψ) =
        c * operatorTrace (canonicalIntegratedAction ℚ G₀ hG₀ g hg) := by
  let _ : ∀ τ, (μG τ).IsMulRightInvariant := fun τ =>
    localPointHaar_chart_rightInvariant F Gd hG _ (signaturePlaceChart D C τ) (μG τ)
  let _ := distinguished_rightInvariant D C hG₀ μU
  let _ : ∀ i, (ν i).IsMulRightInvariant := fun i => definite_rightInvariant (ν i)
  let s := (Fintype.equivFin (E →+* ℝ)).symm
  obtain ⟨c, hc, h⟩ := exists_trace_multiplier D hG₀ hG ht
    _ (attachRealMeasure_haar _ mD (realDivisionMeasure_haar D C s μG) hmD)
    _ (attachRealMeasure_haar _ mU (realUnitaryMeasure_haar D C s μU ν) hmU)
  refine ⟨c, hc, ?_⟩
  intro W _ _ _ ξK ξ κ hξ tests φ f hφ hf hmatch p Δ _ _ _ _ _ tp ψ g hsupp hreg
  let S := divisionTestPlaces E F t
  let T : Finset (Place ℚ) := Finset.univ.disjSum t
  let φS := signatureDivisionTests D C tests hΦ φ
  let fT := signatureUnitaryTests D C tests f
  have hψ := restrictedTest_factorization F S φS U
  have hg := restrictedTest_factorization ℚ T fT (unitaryGoodLevels D)
  have hψt : IsAdelicTestFunction F Gd ψ := by
    refine isAdelicTestFunction_of_factorization F Gd _ U hU hu ?_ φS
      (signatureDivisionTests_archimedean D C tests hΦ φ hG) ?_ ψ hψ
    · exact fun w hw => ho w (fun h => hw (Finset.inr_mem_disjSum.mp h))
    · exact fun w hw => hφ w (Finset.inr_mem_disjSum.mpr hw)
  have hgt : IsAdelicTestFunction ℚ G₀ g := by
    refine isAdelicTestFunction_of_factorization ℚ G₀ t _ (isUniformlyIntegral_unitaryGoodLevels D)
      (eventually_atPlace_mem_unitaryGoodLevels D) ?_ fT
      (signatureUnitaryTests_archimedean D C tests f hG₀) hf g hg
    intro q hq
    have hb : (.inr q : Place ℚ) ∉ divisionBadPlaces D := fun h => hq (Finset.inr_mem_disjSum.mp (ht h))
    obtain ⟨q', he, hh⟩ := exists_isDivisionGoodPlace_of_not_mem D hb
    cases he
    exact ⟨isOpen_unitaryGoodLevels D _, isCompact_unitaryGoodLevels D hh⟩
  have hψI : Integrable ψ (Measure.haar : Measure AG) := hψt.1.1.integrable_of_hasCompactSupport hψt.2.1
  have hgI : Integrable g (Measure.haar : Measure H₀) := test_integrable hgt
  refine ⟨hψt, hgt, hψI, hgI, h C hn hqs p tp S φS U ψ hψt hψI hψ hsupp (μG C.distinguished)
    g hgt hgI (signatureDivisionTests_associated D C tests hΦ φ t)
    (signatureDivisionTests_elliptic D C tests hΦ φ t) hreg (regroupDivisionTest D C s σ φS) fT ?_
    ((isAdelicFactorization_regroupDivisionTest_iff D C s σ φS t U _ hΦ hcomp ψ).mpr hψ) hg⟩
  rintro (w | q) hv
  · have hw : w = Rat.infinitePlace := Subsingleton.elim _ _
    subst w
    exact signatureTests_matching D C tests hΦ φ f s σ
  · exact hmatch q (Finset.inr_mem_disjSum.mp hv)

end Langlands.Shimura.HarrisClozel
