import Langlands.Covering.KazhdanPatterson.KPIrreducibleCellProjection
import Langlands.Covering.KazhdanPatterson.KPIntegralJordanCases

/-! # Simultaneous projection for finite sets of ordinary and genuine competitors -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands BaseChange BaseChange.WeylJacquet
open NormalizedTwoCocycle.Extension (projection inl)
open KTheory CharZeroLocalField Unramified Correspondence HarmonicAnalysis HarmonicAnalysis.Distribution
open _root_.MeasureTheory
open scoped Classical
open private coprime_residueChar_of_abs_eq_one from Langlands.Covering.KazhdanPatterson.KPIntegralJordanCases
attribute [local instance] trivialCoefficientAction heckeFieldTopology heckeFieldValuativeRel
  heckeFieldLocalField heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p)
  {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (e : E.Carrier ≃+* F) (he : Continuous e) (he' : Continuous e.symm)
  {r n : ℕ}
local notation "G" => GeneralLinear (r+1) F
local notation "I" => (singletons (r+1)).leviCongruenceOpenSubgroup F

/-- The genuine irreducible admissible objects for a specified splitting topology. -/
abbrev KPCellCompetitor (σ : CentralTwoCocycle G (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) :=
  letI := D.topology
  {X : KPGenuineSmoothRep.{0,0} σ D.topology ε // X.obj.IsAdmissible ∧ X.obj.IsIrreducible}

section
variable [Fintype (rootsOfUnity n F)] (hn : (n : F) ≠ 0)
  (κ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
local notation "σ" => κ.pointwiseMul (determinantTwist H c)
variable (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist (r := r+1) H c)))) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- A matched pair with the two prescribed traces on given sets of competitors.
The same pair works for every choice of Haar measures. -/
def IsKPFiniteCellProjection (z : Fin (r+1) → ℂˣ)
    (S : Set (AutomorphicObject.{0,0} E r.succPNat)) (T : Set (KPCellCompetitor σ D ε))
    (f : SchwartzBruhat G) (ft : letI := D.topology; SchwartzBruhat (σ).Extension) : Prop :=
  letI := D.topology
  letI := D.isTopologicalGroup
  letI := D.t2Space
  letI := D.locallyCompactSpace
  letI := D.totallyDisconnectedSpace
  IsAntiGenuine (inl σ) ε.val ft ∧ KPStarOrbitalMatch hn κ H c f ft ∧
  (∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure],
    ∀ A ∈ S, Character.distribution μ (kpCellOrdinaryModel E A e he he')
      (kpCellOrdinaryModel_admissible E A e he he') f =
      if HasSphericalSpectrum E A (Eigenvalues.ofTuple z) then (μ.real (I : Set G) : ℂ) else 0) ∧
  (∀ [MeasurableSpace (σ).Extension] [BorelSpace (σ).Extension]
    (ν : Measure (σ).Extension) [ν.IsHaarMeasure], ∀ X ∈ T,
    Character.distribution ν X.val.obj.representation X.property.1 ft =
      if IsKPCharacterLift hn κ H c D ε X.val.obj.representation (kpTupleLinearSeries E e z)
      then (Fintype.card (rootsOfUnity n F) : ℂ) * (ν.real (D.liftSubgroup I : Set (σ).Extension) : ℂ)
      else 0)
end

private theorem finite_exponents {X Y : Type*} {S : Set X} (hS : S.Finite) (m : X → Multiset Y) :
    (⋃ x ∈ S, {y | y ∈ m x}).Finite := by
  apply hS.biUnion
  intro x _
  exact (m x).toFinset.finite_toSet.subset (fun y hy => Multiset.mem_toFinset.mpr hy)

variable [CharZero F] [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1} {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  {c : ℤ}
  {hc : (typeASteinbergProjection (r+1) F).ker ≤ Subgroup.center (TypeASteinbergGroup (r+1) F)}
  {ψ : (typeASteinbergProjection (r+1) F).ker →* rootsOfUnity n F}
  (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)

local notation "K" => steinbergKPCocycle hc ψ n hn hA H 0

include hH hψ in
set_option maxHeartbeats 2500000 in
/-- Construct one interpolated matched pair for arbitrary finite sets of competitors
and an irreducible tuple series with a lifting irreducible tame model. -/
theorem exists_kpFiniteCellProjection [Fintype (rootsOfUnity n F)] (hr : 1 < r+1)
    (h1 : KPMezoAssumptionOne n (r+1) c) (ha : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    {ϖ : Fˣ} (hϖ : ValuativeRel.valuation F (ϖ : F) < 1) (hord : FML.ord F (ϖ : F) = 1) :
    let κ := K
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection σ)) (_ : IsKPNormalizedIntegralSplitData σ D hn)
      (hσ : ∀ t u : Fin (r+1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (z : Fin (r+1) → ℂˣ)
      (Q : KPPrincipalSeriesCharacter σ D ε), IsKPTameTupleSeries E e σ D H c hA hσ ε z Q →
    letI := D.topology
    (kpTupleLinearSeries E e z).IsIrreducible → (Q.principalSeries hn).obj.IsIrreducible →
    IsKPCharacterLift hn κ H c D ε (Q.principalSeries hn).obj.representation (kpTupleLinearSeries E e z) →
    ∀ (S : Set (AutomorphicObject.{0,0} E r.succPNat)) (T : Set (KPCellCompetitor σ D ε)),
      S.Finite → T.Finite → ∃ a : StrictWeight (r+1) →₀ ℂ,
      IsKPFiniteCellProjection E e he he' hn κ H c D ε z S T
        (kpInterpolatedCellTest ϖ a) (kpInterpolatedCoverTest σ D ε.val ϖ a) := by
  intro κ σ D hD hσ ε z Q hQ
  let := D.topology
  let := D.isTopologicalGroup
  let := D.t2Space
  let := D.locallyCompactSpace
  let := D.totallyDisconnectedSpace
  intro hi hiQ hlQ S T hS hT
  have ho : Odd n := Nat.coprime_two_right.mp (h1 2 (by decide) hr).1
  have hnp : n.Coprime (residueChar F) := coprime_residueChar_of_abs_eq_one ha
  have hI : (I).toSubgroup ≤ D.base.toSubgroup := by
    rw [hD.1]
    intro x hx
    have hx' := (singletons (r+1)).leviCongruenceSubgroup_le_integral F hx
    rw [Conductor.principalLevelSubgroup_zero, Conductor.mem_integralSubgroup,
      ← GeneralLinearGroup.mem_integralSubgroup] at hx'
    exact hx'
  let m := fun A : AutomorphicObject.{0,0} E r.succPNat =>
    kpCellExponents (r := r) hϖ (kpCellOrdinaryModel E A e he he') (kpCellOrdinaryModel_admissible E A e he he')
  let mt := fun X : KPCellCompetitor σ D ε =>
    kpCoveredCellExponents σ D hn ho hI hnp hϖ X.val.obj.representation X.property.1
  obtain ⟨a, h⟩ := exists_kpCellInterpolation ((finite_exponents hS m).union (finite_exponents hT mt)) z
  refine ⟨a, kpInterpolatedCoverTest_anti σ D ε.val ϖ a,
    kpInterpolatedCellMatch ε.val ϖ a hn ho hnp κ H c D hI hϖ, ?_, ?_⟩
  · intro _ _ μ _ A hA'
    exact h.spectrum_trace E A e he he' μ hϖ hord hi
      (fun x hx => Or.inl (Set.mem_biUnion hA' hx))
  · intro _ _ ν _ X hX
    have hm : ∀ x ∈ mt X, x ∈ (⋃ A ∈ S, {y | y ∈ m A}) ∪ (⋃ Y ∈ T, {y | y ∈ mt Y}) :=
      fun x hx => Or.inr (Set.mem_biUnion hX hx)
    have hx := kpCellProjection_covered E e he he' hζ hH hψ hr h1 ho hnp ha hϖ hord
      (h1 _ hr le_rfl).2 D hD hI hσ ε z Q hQ hiQ hlQ X.val X.property.1 X.property.2
    rw [h.cover_trace σ D ε.val hn ho hI hnp hϖ X.val.obj.representation X.val.property ν X.property.1 hm, hx]
    split <;> simp

end Langlands.KazhdanPatterson
