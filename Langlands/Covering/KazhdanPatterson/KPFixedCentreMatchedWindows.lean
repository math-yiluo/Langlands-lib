import Langlands.Covering.KazhdanPatterson.KPFixedCentreInverseCoefficient
import Langlands.Covering.KazhdanPatterson.KPCentralFormalDegree
import Langlands.Covering.KazhdanPatterson.KPFixedCentreCoverWindow
import Langlands.Covering.KazhdanPatterson.KPFixedCentreCoefficientMatch
import Langlands.Covering.KazhdanPatterson.KPFixedCentreAdjustment
import Langlands.Covering.KazhdanPatterson.KPQuasicuspidalSquareIntegrabilityProof
import Langlands.AllField.Representation.GodementJacquet.SupercuspidalMatrixSupport

/-! # Matching compact tests for a fixed-centre character lift -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis BaseChange JacquetLanglands
open Classification (HasScalarCharacter)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open private finiteIndex_orderKernel_center from Langlands.Covering.KazhdanPatterson.KPQuasicuspidalSquareIntegrabilityProof
attribute [local instance] trivialCoefficientAction LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  centralQuotientMeasurableSpace centralQuotientBorelSpace

private theorem square_of_compact {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
    {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
    (H : Subgroup G) [H.Normal] [(H ⊔ Subgroup.center G).FiniteIndex]
    (hi : π.IsIrreducible) (ha : IsAdmissible π) {χ : Subgroup.center G →* ℂˣ}
    (hχ : HasCentralCharacterRep π χ) (hu : ∀ z, ‖(χ z : ℂ)‖ = 1)
    (hc : ∀ (ℓ : SmoothDual π) (v : V), HasCompactSupport (matrixCoefficient (π.comp H.subtype) ℓ.val v))
    (μ : Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure] : IsSquareIntegrableModCenter π μ := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) π.asModule
  let w : UnitaryCentralCharacter π :=
    ⟨χ, isOpen_ker_of_scalar_action π ha.1 (Subgroup.center G).subtype
      continuous_subtype_val χ hχ, hu, hχ⟩
  have : IsClosed (Subgroup.center G : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  refine ⟨ha, w, fun ℓ v => ?_⟩
  exact (w.continuous_coefficientNorm ℓ.val v (ha.1 v)).memLp_of_hasCompactSupport
    (w.hasCompactSupport_coefficientNorm_of_finiteIndex H ℓ.val (hc ℓ) v)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} [NeZero n] {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
local notation "G" => GeneralLinear r F

private theorem ordinary_square (hr : 0 < r) {π : Representation ℂ G W}
    (hi : π.IsIrreducible) (hsc : GeneralLinear.IsSupercuspidal π)
    {χ : Subgroup.center G →* ℂˣ} (hχ : HasCentralCharacterRep π χ) (hu : ∀ z, ‖(χ z : ℂ)‖ = 1) :
    IsSquareIntegrable π := by
  cases r with
  | zero => omega
  | succ k =>
    let T := LocalFieldData.ofInstances F
    let H := (T.determinantNorm (k+1)).ker
    have : (H ⊔ Subgroup.center (GeneralLinear (k+1) F)).FiniteIndex :=
      AllField.GodementJacquet.determinantNorm_ker_sup_center_finiteIndex T
    intro μ _
    exact square_of_compact H hi hsc.1 hχ hu (fun ℓ v =>
      AllField.GodementJacquet.hasCompactSupport_determinantUnit_coefficient T hr π hsc v ℓ.val ℓ.property) μ

section Pair
variable (hn : (n : F) ≠ 0) (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
local notation "σ" => K.pointwiseMul (determinantTwist H c)
local notation "E" => NormalizedTwoCocycle.Extension (σ)

/-- Two compact tests with vanishing constant terms whose central averages
match at every regular power. The covered test transforms inversely under the kernel. -/
def IsKPCuspWindowPair (D : LocalSplitData (projection σ))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    [MeasurableSpace (Subgroup.center G)] [MeasurableSpace (Subgroup.center E)]
    (m : Measure (Subgroup.center G)) (p : Measure (Subgroup.center E))
    (χ : Subgroup.center G →* ℂˣ) (Ω : Subgroup.center E →* ℂˣ) (l : SchwartzBruhat G) (y : E → ℂ) : Prop :=
  letI := D.topology
  letI : MeasurableSpace E := borel _
  HasVanishingConstantTerms (l : G → ℂ) ∧ IsLocallyConstant y ∧ HasCompactSupport y ∧
  IsCoverSupercuspForm σ y ∧ (∀ a g, y (inl σ a * g) = (↑(ε.val a)⁻¹ : ℂ) * y g) ∧
  ∀ x : G, IsRegularSemisimple (x ^ n) →
    KPHeckeIntegralIdentity σ (centerAverage m χ l) (centerAverage p Ω y) x (kpTwistedStarMap hn K H c x)
end Pair

variable [CharZero F] {hn : (n : F) ≠ 0} {K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {ρ : Representation ℂ (K.pointwiseMul (determinantTwist H c)).Extension V}
  {π : Representation ℂ (GeneralLinear r F) W} {ω : Fˣ →* ℂˣ}
  {χ : Subgroup.center (GeneralLinear r F) →* ℂˣ}
  {Ω : Subgroup.center (K.pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
local notation "σ" => K.pointwiseMul (determinantTwist H c)
local notation "E" => NormalizedTwoCocycle.Extension (σ)
local notation "Q" => E ⧸ Subgroup.center E

/-- Supercuspidality on the ordinary side and quasicuspidality on the cover
supply a matching pair with nonzero ordinary trace whose covered central average
is an inverse coefficient of the given lift. -/
theorem IsKPCharacterLiftWithCentre.exists_selectingWindowPair
    (h : IsKPCharacterLiftWithCentre hn K H c D ε Ω ρ π)
    (hζ : (primitiveRoots n F).Nonempty) (hr : 0 < r)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hdiag : ∀ s u : Fin r → Fˣ, (σ) (diagonalUnits s, diagonalUnits u) = torusPairing H c s u)
    (hω : HasScalarCharacter π GeneralLinear.scalar ω) (htr : ∀ z : rootsOfUnity n F, ω z = 1)
    (hχ : HasCentralCharacterRep π χ) (hu : ∀ z, ‖(χ z : ℂ)‖ = 1) (hu' : ∀ z, ‖(Ω z : ℂ)‖ = 1)
    (hsc : GeneralLinear.IsSupercuspidal π) (hqc : IsKPQuasicuspidal σ D hn ρ)
    [MeasurableSpace G] [BorelSpace G] (α : Measure G) [α.IsHaarMeasure] :
    letI := D.topology
    ∀ [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
      [MeasurableSpace (Subgroup.center E)] [BorelSpace (Subgroup.center E)]
      (m : Measure (Subgroup.center G)) (p : Measure (Subgroup.center E))
      [m.IsHaarMeasure] [p.IsHaarMeasure],
    ∃ (l : SchwartzBruhat G) (y : E → ℂ), Character.distribution α π hsc.1 l ≠ 0 ∧
      IsKPInverseCoefficient ρ (centerAverage p Ω y) ∧
      IsKPCuspWindowPair hn K H c D ε m p χ Ω l y := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  let : MeasurableSpace E := borel _
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace Q := borel _
  have : BorelSpace Q := ⟨rfl⟩
  have : IsClosed (Subgroup.center E : Set E) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  let μ : Measure Q := Measure.haar
  have : μ.IsHaarMeasure := by unfold μ; infer_instance
  have : (μ.map (kpCentralQuotientProjection σ)).IsHaarMeasure :=
    isHaarMeasure_map_kpCentralQuotientProjection σ D hn (fun a => Subtype.ext a.property) μ
  have hπ := ordinary_square hr h.2.2.2.1 hsc hχ hu
  obtain ⟨ha,_⟩ := h.2.2.2.2
  have hρ : IsSquareIntegrableModCenter ρ μ := by
    let J := (kpDeterminantOrder σ).ker
    have : (J ⊔ Subgroup.center E).FiniteIndex := finiteIndex_orderKernel_center σ hn hr
    refine square_of_compact J h.2.1 ha h.1 hu' (fun ℓ v => ?_) μ
    exact hasCompactSmoothDualCoefficients_kpDeterminantOrder_ker σ D hn hr (SmoothRep.of ρ ha.1)
      hqc v ℓ.val (isSmoothVector_comp (ρ := ρ.dual) J.subtype continuous_subtype_val ℓ.property)
  intro _ _ _ _ m p _ _
  obtain ⟨l,hl,hc,hf⟩ := exists_kpOrdinaryWindow α m (μ.map (kpCentralQuotientProjection σ))
    hr h.2.2.2.1 hsc hπ hχ
  obtain ⟨u,hU⟩ := exists_kpNormalizedCoverCoefficient σ D hn μ ρ hρ h.2.1
  let t := kpCoefficientScale F r n c
  obtain ⟨hy,hk,hs,he⟩ := IsKPNormalizedCoefficient.coverWindow σ D hn ρ p t u hr hqc Ω h.1 hu' ha.1 hU
  refine ⟨l,kpCoverWindow σ p t u,hl,?_,hc,hy,hk,hs,?_,?_⟩
  · have := LocalFieldTopology.generalLinear_nonarchimedean F r
    have := D.nonarchimedeanGroup
    have := kpCentralQuotient_haar_isMulRightInvariant σ D hn μ
    have := Langlands.isInvInvariant_of_isMulRightInvariant μ
    have hcof := Aubert.General.compactOpenCofinal_of_nonarchimedean E
    rw [he]
    exact hU.inverseCoefficient hρ h.2.1 hcof t
  · intro a g
    have ha' : ‖(ε.val a : ℂ)‖ = 1 := by
      apply Complex.norm_eq_one_of_pow_eq_one (n := n) _ (NeZero.ne n)
      rw [← Units.val_pow_eq_pow_val, ← map_pow, show a ^ n = 1 from Subtype.ext a.property,
        map_one, Units.val_one]
    exact kpCoverWindow_anti σ ρ p t u hU a (ε.val a) ha' (h.2.2.1 a) g
  · rw [he]
    exact h.2.orbital_of_coefficients hζ hr hH hdiag hω htr hπ μ hρ hf hU

/-- Supercuspidality on the ordinary side and quasicuspidality on the cover
supply a matching pair with nonzero ordinary trace, for arbitrary central measures. -/
theorem IsKPCharacterLiftWithCentre.exists_cuspWindowPair
    (h : IsKPCharacterLiftWithCentre hn K H c D ε Ω ρ π)
    (hζ : (primitiveRoots n F).Nonempty) (hr : 0 < r)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hdiag : ∀ s u : Fin r → Fˣ, (σ) (diagonalUnits s, diagonalUnits u) = torusPairing H c s u)
    (hω : HasScalarCharacter π GeneralLinear.scalar ω) (htr : ∀ z : rootsOfUnity n F, ω z = 1)
    (hχ : HasCentralCharacterRep π χ) (hu : ∀ z, ‖(χ z : ℂ)‖ = 1) (hu' : ∀ z, ‖(Ω z : ℂ)‖ = 1)
    (hsc : GeneralLinear.IsSupercuspidal π) (hqc : IsKPQuasicuspidal σ D hn ρ)
    [MeasurableSpace G] [BorelSpace G] (α : Measure G) [α.IsHaarMeasure] :
    letI := D.topology
    ∀ [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
      [MeasurableSpace (Subgroup.center E)] [BorelSpace (Subgroup.center E)]
      (m : Measure (Subgroup.center G)) (p : Measure (Subgroup.center E))
      [m.IsHaarMeasure] [p.IsHaarMeasure],
    ∃ (l : SchwartzBruhat G) (y : E → ℂ), Character.distribution α π hsc.1 l ≠ 0 ∧
      IsKPCuspWindowPair hn K H c D ε m p χ Ω l y := by
  intro _ _ _ _ m p _ _
  obtain ⟨l,y,hl,_,hp⟩ := h.exists_selectingWindowPair hζ hr hH hdiag hω htr hχ hu hu' hsc hqc α m p
  exact ⟨l,y,hl,hp⟩

end Langlands.KazhdanPatterson
