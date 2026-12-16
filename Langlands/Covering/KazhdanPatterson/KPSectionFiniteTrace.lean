import Langlands.Covering.KazhdanPatterson.KPSectionInterpolation
import Langlands.Covering.KazhdanPatterson.KPSectionSpectrum
import Langlands.Covering.KazhdanPatterson.KPCellProjectionLevel
import Langlands.Representation.Unramified.SphericalSpectrumUniquenessProof

/-! # Simultaneous trace interpolation at fixed cell levels -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands BaseChange
open NormalizedTwoCocycle.Extension (projection inl)
open KTheory CharZeroLocalField Unramified Correspondence Hecke.TestFunction
open HarmonicAnalysis HarmonicAnalysis.Distribution _root_.MeasureTheory
open scoped Classical
open private finite_exponents from Langlands.Covering.KazhdanPatterson.KPFiniteCellProjection
open private projection_mem distribution_eq_zero_of_fixed_subsingleton from
  Langlands.Covering.KazhdanPatterson.KPCellProjectionLevel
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

/-- The ordinary parameter, extended by `none` on nonspherical objects. -/
def kpCellLinearSpectrum (A : AutomorphicObject.{0,0} E r.succPNat) : Option (Eigenvalues (r+1)) :=
  if h : ∃ t, HasSphericalSpectrum E A t then some h.choose else none

theorem kpCellLinearSpectrum_eq_some (A : AutomorphicObject.{0,0} E r.succPNat)
    (t : Eigenvalues (r+1)) : kpCellLinearSpectrum E A = some t ↔ HasSphericalSpectrum E A t := by
  unfold kpCellLinearSpectrum
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun heq => heq ▸ h.choose_spec, sphericalSpectrumUniqueness p E r A _ t h.choose_spec⟩
  next h => simp [show ¬HasSphericalSpectrum E A t from fun ht => h ⟨_, ht⟩]

variable [Fintype (rootsOfUnity n F)]

theorem kpSectionInterpolatedTest_mem (σ : CentralTwoCocycle G (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (ε : rootsOfUnity n F →* ℂˣ) (ϖ : Fˣ) (a : StrictWeight (r+1) →₀ ℂ) :
    letI := D.topology
    kpSectionInterpolatedTest σ D H c ε ϖ a ∈ biInvariant (D.liftSubgroup I) (D.liftSubgroup I) := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.t2Space
  apply Submodule.sum_mem
  intro w _
  apply Submodule.smul_mem
  unfold kpSectionCellTest
  apply Submodule.smul_mem
  unfold kpProjectedRegularCellTest
  apply Submodule.smul_mem
  apply projection_mem σ D ε
  unfold kpCoveredRegularCellTest
  apply Submodule.smul_mem
  exact doubleCosetIndicator_mem (D.liftOpenSubgroup I) _ _

variable {hn : (n : F) ≠ 0} (κ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
local notation "σ" => κ.pointwiseMul (determinantTwist H c)
variable (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist (r := r+1) H c))))
  (hD : IsKPNormalizedIntegralSplitData (κ.pointwiseMul (determinantTwist H c)) D hn)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (b : Option (Eigenvalues (r+1)) → ℂ)

/-- Matched tests prescribing the same spherical function, with the respective
cell volume factors, for all choices of Haar measures. -/
def IsKPSectionTracePair (ϖ : Fˣ) (S : Set (AutomorphicObject.{0,0} E r.succPNat))
    (T : Set (KPCellCompetitor σ D ε)) (a : StrictWeight (r+1) →₀ ℂ) : Prop :=
  letI := D.topology
  letI := D.isTopologicalGroup
  letI := D.t2Space
  letI := D.locallyCompactSpace
  letI := D.totallyDisconnectedSpace
  let f := kpInterpolatedCellTest ϖ a
  let ft := kpSectionInterpolatedTest σ D H c ε.val ϖ a
  IsAntiGenuine (inl σ) ε.val ft ∧ KPStarOrbitalMatch hn κ H c f ft ∧
  (∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure],
    ∀ A ∈ S, Character.distribution μ (kpCellOrdinaryModel E A e he he')
      (kpCellOrdinaryModel_admissible E A e he he') f =
        (μ.real (I : Set G) : ℂ) * b (kpCellLinearSpectrum E A)) ∧
  (∀ [MeasurableSpace (σ).Extension] [BorelSpace (σ).Extension]
    (ν : Measure (σ).Extension) [ν.IsHaarMeasure], ∀ X ∈ T,
    Character.distribution ν X.val.obj.representation X.property.1 ft =
      (Fintype.card (rootsOfUnity n F) : ℂ) * (ν.real (D.liftSubgroup I : Set (σ).Extension) : ℂ) *
        b (kpSectionSpectrum hD E X.val ϖ ν X.property.1))

variable [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hκ : ∀ t u : Fin (r+1) → Fˣ, κ (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
  (hnp : n.Coprime (residueChar F)) {ϖ : Fˣ}
  (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  (hgen : HasKPStandardGenerators F r ϖ) (hb : b none = 0)

include hζ hn1 hH hκ hnp hϖ hgen hb in
theorem exists_kpSectionTracePair_finite (S : Set (AutomorphicObject.{0,0} E r.succPNat))
    (T : Set (KPCellCompetitor σ D ε)) (hS : S.Finite) (hT : T.Finite) :
    ∃ a, IsKPSectionTracePair E e he he' κ H c D hD ε b ϖ S T a := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.t2Space
  let _ := D.locallyCompactSpace
  let _ := D.totallyDisconnectedSpace
  have hσ : ∀ t u : Fin (r+1) → Fˣ, (σ) (diagonalUnits t, diagonalUnits u) = torusPairing H c t u := by
    intro t u
    rw [CentralTwoCocycle.pointwiseMul_apply, hκ, determinantTwist_apply,
      determinant_diagonalUnits, determinant_diagonalUnits, torusPairing_apply,
      zpow_zero, mul_one, torusPairing_apply]
    rfl
  have hI := kpCellLevel_le_base σ D hD
  let m := fun A : AutomorphicObject.{0,0} E r.succPNat =>
    kpCellExponents (r := r) hϖ.1 (kpCellOrdinaryModel E A e he he') (kpCellOrdinaryModel_admissible E A e he he')
  let mt := fun X : KPCellCompetitor σ D ε =>
    kpSectionCellExponents σ D H c hσ hn hI hnp hϖ.1 X.val.obj.representation X.property.1
  obtain ⟨a, h⟩ := exists_kpSectionInterpolation ((finite_exponents hS m).union (finite_exponents hT mt)) b hb
  refine ⟨a, kpSectionInterpolatedTest_anti σ D H c ε.val ϖ a,
    kpSectionInterpolatedTest_match H c ε.val ϖ a hn hζ κ hH hκ D hD hnp hϖ.1, ?_, ?_⟩
  · intro _ _ μ _ A hA
    refine h.linear_trace μ hϖ.1 _ _ (fun x hx => Or.inl (Set.mem_biUnion hA hx)) _ ?_
    intro z ho
    simp only [kpCellLinearSpectrum_eq_some]
    exact kpCellProjection_linear E e he he' A (kpCellOrdinaryModel E A e he he') _
      (Representation.Equiv.refl _) hϖ.1 (ord_eq_one_of_isUniformizingElement hϖ) ho
  · intro _ _ ν _ X hX
    refine h.cover_trace σ D H c hσ ε.val hn hI hnp hϖ.1 _ X.val.property ν X.property.1
      (fun x hx => Or.inr (Set.mem_biUnion hX hx)) _ ?_
    intro z ho
    change (kpSectionCellCount hD H c hσ hnp hϖ.1 X.val.obj X.property.1 z : ℂ) / kpWeylCount z = _
    rw [kpSectionCellCount_eq hD hζ hn1 (fun a => Subtype.ext a.property)
      H c hH hσ hϖ E e he he' X.val hnp hgen z ho ν X.property.1 X.property.2]
    split
    · exact div_self (Nat.cast_ne_zero.mpr (kpWeylCount_ne_zero z))
    · simp

include hζ hn1 hH hκ hnp hϖ hgen hb in
/-- One pair suffices even for infinite sets if the competitors with a
nontrivial fixed space at the cell level form finite subsets. -/
theorem exists_kpSectionTracePair (S : Set (AutomorphicObject.{0,0} E r.succPNat))
    (T : Set (KPCellCompetitor σ D ε))
    (hS : {A ∈ S | Nontrivial (fixedVectors (kpCellOrdinaryModel E A e he he') (I).toSubgroup)}.Finite)
    (hT : letI := D.topology
      {X ∈ T | Nontrivial (fixedVectors X.val.obj.representation (D.liftSubgroup I))}.Finite) :
    ∃ a, IsKPSectionTracePair E e he he' κ H c D hD ε b ϖ S T a := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.t2Space
  let _ := D.locallyCompactSpace
  let _ := D.totallyDisconnectedSpace
  have h := exists_kpSectionTracePair_finite E e he he' κ H c D hD ε b hζ hn1 hH hκ hnp hϖ hgen hb
  obtain ⟨a, ha, hm, ho, hg⟩ := h _ _ hS hT
  refine ⟨a, ha, hm, ?_, ?_⟩
  · intro _ _ μ _ A hA
    by_cases hI : Nontrivial (fixedVectors (kpCellOrdinaryModel E A e he he') (I).toSubgroup)
    · exact ho μ A ⟨hA, hI⟩
    obtain ⟨a', _, _, ha', _⟩ := h {A} ∅ (Set.finite_singleton _) Set.finite_empty
    refine Eq.trans ?_ (ha' μ A (Set.mem_singleton A))
    exact (distribution_eq_zero_of_fixed_subsingleton μ _ _ (kpInterpolatedCellTest_mem ϖ a) hI).trans
      (distribution_eq_zero_of_fixed_subsingleton μ _ _ (kpInterpolatedCellTest_mem ϖ a') hI).symm
  · intro _ _ ν _ X hX
    by_cases hI : Nontrivial (fixedVectors X.val.obj.representation (D.liftSubgroup I))
    · exact hg ν X ⟨hX, hI⟩
    obtain ⟨a', _, _, _, ha'⟩ := h ∅ {X} Set.finite_empty (Set.finite_singleton _)
    refine Eq.trans ?_ (ha' ν X (Set.mem_singleton X))
    exact (distribution_eq_zero_of_fixed_subsingleton ν _ _ (K := D.liftOpenSubgroup I)
      (kpSectionInterpolatedTest_mem σ D H c ε.val ϖ a) hI).trans
      (distribution_eq_zero_of_fixed_subsingleton ν _ _ (K := D.liftOpenSubgroup I)
        (kpSectionInterpolatedTest_mem σ D H c ε.val ϖ a') hI).symm

end Langlands.KazhdanPatterson
