import Langlands.Covering.KazhdanPatterson.KPCoverCompactTraceLocalization
import Langlands.BaseChange.SubgroupCharacter.SubgroupDescendedFourierVanishing

/-! # Fourier vanishing for the semisimple descent of a cover character -/

noncomputable section

namespace Langlands.KazhdanPatterson

universe u v uW

open BaseChange MeasureTheory Measure HarmonicAnalysis UnitConjugation Character Set Function
  Metric _root_.Topology
open NormalizedTwoCocycle.Extension (projection)

local notation "L(" A "," h ")" => OpenAddSubgroup.toAddSubgroup
  (IsUltrametricDist.closedBall_openAddSubgroup A h)

attribute [local instance] trivialCoefficientAction

variable {F : Type u} {C₀ : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CommGroup C₀] [CharZero F]

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : CompleteSpace F := LocalGalois.localNormedField_complete F
private local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
private local instance : ProperSpace F :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F

variable {A : Type v} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
  {κ : CentralTwoCocycle Aˣ C₀} {D : LocalSplitData (projection κ)} {s : κ.Extension}
  (B₀ : CoverSemisimpleSlice (F := F) κ D s)

local notation "α" => unitConjugationAlgEquiv (F := F) (projection κ s)
local notation "S" => adjointFixedAlgebra α
local notation "G" => κ.Extension

namespace CoverSemisimpleSlice

variable [IsUltrametricDist A]
private local instance : IsUltrametricDist S := IsUltrametricDist.subtype (fun x : A => x ∈ S)
private local instance : ProperSpace S := FiniteDimensional.proper F S

variable [ProperSpace A] [SecondCountableTopology A] [CompactOpenExhaustion A]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]

/-- The additive distribution agrees with the slice distribution after transfer
of small tests through the exponential chart and the additive unit coordinate. -/
def HasExponentialTestAgreement (Dexp : Distribution S) (T : Distribution B₀.domain) : Prop :=
  ∃ δ > (0 : ℝ), ∀ (t : ℝ) (ht : 0 < t) (ht₁ : t < 1), t ≤ δ →
    ∀ htU : closedBall (0 : S) t ⊆ B₀.domain,
      let M := normUnitCongruence (R := S) ht.le ht₁
      ∀ E : closedBall (0 : S) t ≃ₜ M,
        (∀ x, ((E x).val : S) = NormedSpace.exp (x : S)) →
        ExponentialTraceChartAgreement (IsUltrametricDist.isOpen_closedBall (0 : S) ht.ne') E
          (B₀.isOpenEmbedding_normSlice ht ht₁ htU) Dexp T

/-- Vanishing on Fourier transforms of large dual-lattice translates away from
the cone over a neighborhood of the nilpotent annulus. -/
def HasDescendedFourierVanishing [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (S)ˣ]
    [BorelSpace (S)ˣ] (ρ : Measure S) [ρ.IsAddHaarMeasure]
    (ψ : UnitaryAdditiveCharacter F) : Prop :=
  letI := D.topology
  letI := D.isTopologicalGroup
  letI := D.t2Space
  ∀ [SecondCountableTopology G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {W : Type uW} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ G W) (hπ : IsAdmissible π)
    (P : SchwartzBruhat (G × B₀.domain) →ₗ[ℂ] SchwartzBruhat G) (T : Distribution B₀.domain)
    (Γ : Subgroup Sˣ) (Dexp : Distribution S),
  HasSmallLiftConjugation D →
  Module.End.IsSemisimple (α).toLinearMap →
  ExponentialProductStraighteningStatement F A →
  ExponentialProductStraighteningStatement F S →
  π.IsIrreducible →
  SchwartzBruhat.IsTestPushforward (ν.prod (ρ.comap (Subtype.val : B₀.domain → S))) ν
    B₀.conjugation P →
  (Character.distribution ν π hπ).comp P = Distribution.tensor (Distribution.ofMeasure ν) T →
  IsOpen (Γ : Set Sˣ) → IsSubgroupConjugationInvariant Γ Dexp →
  B₀.HasExponentialTestAgreement Dexp T →
  let eA := pairingCharacter ψ (Langlands.Algebra.regularTraceForm F A)
  let eS := pairingCharacter ψ (adjointFixedTracePairing α)
  IsSelfDualBicharacter eA → ∀ heS : IsSelfDualBicharacter eS,
  ∀ (d : F), 1 < ‖d‖ → ∀ (V : Set S), IsOpen V → nilpotentAnnulus d S ⊆ V →
  ∃ ε > (0 : ℝ), ∀ (t : ℝ) (ht : 0 < t), t < 1 → t ≤ ε → closedBall (0 : S) t ⊆ B₀.splitDomain →
    let Lₜ := L(S, ht)
    let Adual := heS.annihilator (Lₜ : Set S)
    let hLo : IsOpen (Lₜ : Set S) := IsUltrametricDist.isOpen_closedBall _ ht.ne'
    let hLc : IsCompact (Lₜ : Set S) := isCompact_closedBall _ _
    letI : SecondCountableTopology S :=
      (show IsEmbedding (Subtype.val : S → A) from IsEmbedding.subtypeVal).secondCountableTopology
    letI : CompactOpenExhaustion S := compactOpenExhaustion_of_ultrametric S
    ∃ b > (0 : ℝ), ∀ Z : S, b < ‖Z‖ → (¬ ∃ a : F, a ≠ 0 ∧ a • Z ∈ V) →
      Dexp (bicharacterFourierSB ρ heS (latticeCosetTest Adual
        (heS.isOpen_annihilator hLc) (heS.isCompact_annihilator_compactOpen Lₜ hLo hLc) Z)) = 0

set_option maxHeartbeats 4500000 in
theorem descendedFourierVanishing [IsSemisimpleRing A] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace (S)ˣ] [BorelSpace (S)ˣ] (ρ : Measure S) [ρ.IsAddHaarMeasure]
    (ψ : UnitaryAdditiveCharacter F) :
    HasDescendedFourierVanishing.{u, v, uW} B₀ ρ ψ := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  intro _ _ _ _ _ ν _ _ W _ _ π hπ P T Γ Dexp hconj hα hStraighten hStraightenS hirr hP hT
    hΓ hInv hAgree eA eS heA heS d hd V hV hNV
  let : SecondCountableTopology S := IsEmbedding.subtypeVal.secondCountableTopology
  let : CompactOpenExhaustion S := compactOpenExhaustion_of_ultrametric S
  have hPair (k : Sˣ) (x z : S) :
      eS (conjugationHomeomorph k x) (conjugationHomeomorph k z) = eS x z :=
    congrArg (fun a : F => ψ.complex a) (adjointFixedTracePairing_conjugation α k x z)
  obtain ⟨U₀, hU₀, hNU₀, hTransfer⟩ := nilpotentOrbitRescaling d V hV hNV
  have hNil (x : S) (h₁ : 1 / ‖d‖ ≤ ‖x‖) (h₂ : ‖x‖ ≤ 1) (hx : IsNilpotent x) : x ∈ U₀ :=
    hNU₀ ⟨h₁, h₂, hx⟩
  obtain ⟨εLoc, hεLoc, bLoc, hbLoc, hLoc⟩ :=
    B₀.compactTraceLocalization ρ ψ ν π hπ P T hconj hα hStraighten hirr hP hT
      heA heS d hd U₀ hU₀ hNil
  obtain ⟨εExp, hεExp, hExp⟩ := exponentialCongruenceHaar (F := F) (A := S)
  obtain ⟨c, hc, εOrb, hεOrb, hSmall, hOrbit⟩ := normUnitOrbitCharacter heS hStraightenS hPair
  obtain ⟨εAgree, hεAgree, hCharts⟩ := hAgree
  obtain ⟨εK, hεK, hKsub⟩ := exists_normUnitCongruence_subset_subgroup D.base.toSubgroup D.base.isOpen
  obtain ⟨εΓ, hεΓ, hΓsub⟩ := exists_normUnitCongruence_subset_subgroup Γ hΓ
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  refine ⟨min (min εAgree εExp) (min (min εLoc εOrb) (min εK (εΓ / c))),
    lt_min (lt_min hεAgree hεExp) (lt_min (lt_min hεLoc hεOrb) (lt_min hεK (div_pos hεΓ hc₀))),
    ?_⟩
  intro t ht ht₁ htε htU
  have htAgree : t ≤ εAgree := (htε.trans (min_le_left _ _)).trans (min_le_left _ _)
  have htExp : t ≤ εExp := (htε.trans (min_le_left _ _)).trans (min_le_right _ _)
  have htLoc : t ≤ εLoc :=
    ((htε.trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
  have htOrb : t ≤ εOrb :=
    ((htε.trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
  have htKε : t ≤ εK :=
    ((htε.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have htΓ : t ≤ εΓ / c :=
    ((htε.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have htK : (normUnitCongruence (R := A) ht.le ht₁ : Set Aˣ) ⊆ D.base := hKsub t ht ht₁ htKε
  obtain ⟨expChart, hExpChart, _⟩ := hExp t ht ht₁ htExp
  let Lₜ := L(S, ht)
  let Adual := heS.annihilator (Lₜ : Set S)
  let M := normUnitCongruence (R := S) ht.le ht₁
  let hb := B₀.isOpenEmbedding_normSlice ht ht₁ (htU.trans B₀.splitDomain_subset)
  let : CompactSpace M := isCompact_iff_compactSpace.mp (isCompact_normUnitCongruence ht.le ht₁)
  have hLo : IsOpen (Lₜ : Set S) := IsUltrametricDist.isOpen_closedBall _ ht.ne'
  have hLc : IsCompact (Lₜ : Set S) := isCompact_closedBall _ _
  have hAc : IsCompact (Adual : Set S) := heS.isCompact_annihilator_compactOpen Lₜ hLo hLc
  have hSmallT : max 1 ‖(1 : S)‖ * (c * t) < 1 := by
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htOrb hc₀.le)
      (zero_le_one.trans (le_max_left _ _))).trans_lt hSmall
  have hct₀ : 0 ≤ c * t := mul_nonneg hc₀.le ht.le
  have hct : 0 < c * t := mul_pos hc₀ ht
  have hct₁ : c * t < 1 := (le_mul_of_one_le_left hct₀ (le_max_left _ _)).trans_lt hSmallT
  have hctΓ : c * t ≤ εΓ := by
    rw [le_div_iff₀ hc₀] at htΓ
    linarith
  let B := normUnitCongruence (R := S) hct₀ hct₁
  have hBΓ : B ≤ Γ := fun k hk => hΓsub (c * t) hct hct₁ hctΓ hk
  have hNorm (k : Sˣ) (hk : k ∈ B) (x : S) : ‖conjugationHomeomorph k x‖ = ‖x‖ :=
    norm_conjugation_eq_of_mem_normUnitCongruence hct₀ hct₁ hSmallT hk x
  have hPres (k : Sˣ) (hk : k ∈ B) (x : S) (hx : x ∈ Lₜ) : conjugationHomeomorph k x ∈ Lₜ := by
    change dist (conjugationHomeomorph k x) 0 ≤ t
    rw [dist_zero_right, hNorm k hk]
    exact dist_zero_right x ▸ hx
  obtain ⟨b, hb₀, hbSpec⟩ := hTransfer B Adual bLoc hAc hbLoc hNorm
  refine ⟨b, hb₀, fun Z hZ hCone => ?_⟩
  obtain ⟨O, hO, hOne, X, hAdd, hModule, hFin, τ, hτ, hTrace⟩ := hOrbit t ht ht₁ hct₁ htOrb Z
  let : AddCommGroup X := hAdd
  let : Module ℂ X := hModule
  let : FiniteDimensional ℂ X := hFin
  let τS : SmoothRep.{0, v, v} ℂ M := SmoothRep.of τ hτ
  let : FiniteDimensional ℂ τS := hFin
  have hEval := subgroupExponentialTraceFourier heS ρ ht ht₁ expChart hb Dexp T B Z O τ hτ
    hExpChart (hCharts t ht ht₁ htAgree (htU.trans B₀.splitDomain_subset) expChart hExpChart) (hInv.mono hBΓ) hPres
    (fun k _ => hPair k) hO hOne hTrace
  apply hEval.mp
  by_contra hNonzero
  obtain ⟨Y, hY, hRescale⟩ := hLoc t ht ht₁ htLoc htK htU Z B O τS hO hTrace hNonzero
  obtain ⟨hYL, hBack⟩ := hbSpec Z Y hZ hY
  obtain ⟨a, ha, _, haNorm, haU₀⟩ := hRescale hYL
  exact hCone (hBack ⟨a, ha, haNorm, haU₀⟩)

end CoverSemisimpleSlice

end Langlands.KazhdanPatterson
