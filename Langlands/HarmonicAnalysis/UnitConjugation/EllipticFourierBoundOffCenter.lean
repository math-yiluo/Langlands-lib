import Langlands.HarmonicAnalysis.UnitConjugation.SliceAverageFourierSupport
import Langlands.HarmonicAnalysis.UnitConjugation.SliceWeightedDensity
import Langlands.HarmonicAnalysis.UnitConjugation.LieSemisimpleSliceNeighborhood
import Langlands.HarmonicAnalysis.UnitConjugation.AdjointDiscriminantDegree
import Langlands.HarmonicAnalysis.UnitConjugation.TraceFormPairing
import Langlands.HarmonicAnalysis.UnitConjugation.PairingUnitHaar
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierStabilityFromDensity
import Langlands.HarmonicAnalysis.UnitConjugation.EllipticOrbitalAveragingComparison
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierRegularityProof
import Langlands.HarmonicAnalysis.Distribution.WeightedDensity

/-! # The weighted elliptic Fourier bound away from the central nilpotent translates -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function MeasureTheory Module QuotientIntegration Set _root_.Topology
open FourierBoundReduction FourierRegularityReduction
open Hecke.TestFunction (pullback)
open scoped _root_.Topology

universe u v

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

/-- The regular orbital bound restricted to semisimple algebras of dimension
strictly below the supplied natural number, over one field. -/
def RegularOrbitalBoundsBelow (n : ℕ) : Prop :=
  ∀ (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A]
    [MeasurableSpace Aˣ] [BorelSpace Aˣ],
    letI := IsModuleTopology.isTopologicalRing F A
    finrank F A < n →
    ∀ (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
      (μ : AdditiveHaarMeasure A) (D : Set A) (R : Distribution A),
      R ∈ regularOrbitals F D →
      HasWeightedDensity μ.measure (adjointEtaWeight F)
        (distributionFourier ψ hB.isSymm hB.nondegenerate μ R)

variable {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]

local notation "Q" => (Aˣ ⧸ Subgroup.center Aˣ)
local notation "wη" => adjointEtaWeight F

omit [CharZero F] [IsSemisimpleRing A] [TopologicalSpace A] [IsModuleTopology F A]
  [IsTopologicalRing A] [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] in
private theorem adjointEtaWeight_neg (y : A) : wη (-y) = wη y := by
  have he : adjointEta F (-y) = (-1 : F) ^ (finrank F A - lieAlgebraRank F A) * adjointEta F y := by
    simpa only [neg_one_smul] using adjointEta_smul F (-1 : F) y
  simp [adjointEtaWeight, absE_toReal_eq_residueNormalizedAbsoluteValue, he]

private def integralDensityDistribution [T2Space A]
    (μ : Measure A) (θ : A → ℂ) (hθ : LocallyIntegrable θ μ) : Distribution A :=
  { toFun := fun f => ∫ y, θ y * f y ∂μ
    map_add' := fun f g => by
      change (∫ y, θ y * (f y + g y) ∂μ) = _
      simp_rw [mul_add]
      exact integral_add
        (hθ.integrable_smul_right_of_hasCompactSupport f.continuous f.hasCompactSupport)
        (hθ.integrable_smul_right_of_hasCompactSupport g.continuous g.hasCompactSupport)
    map_smul' := fun c f => by
      change (∫ y, θ y * (c * f y) ∂μ) = c * ∫ y, θ y * f y ∂μ
      simp_rw [mul_left_comm (θ _) c, integral_const_mul] }

variable [MeasurableSpace (Aˣ ⧸ Subgroup.center Aˣ)] [BorelSpace (Aˣ ⧸ Subgroup.center Aˣ)]

omit [CharZero F] [IsSemisimpleRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] in
private theorem isConjugationInvariant_of_average
    (μ : AdditiveHaarMeasure A)
    (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B) (ν : Measure Q)
    [ν.IsMulRightInvariant] (h : SchwartzBruhat A) (D : Distribution A)
    (hD : ∀ f : SchwartzBruhat A, D f =
      ∫ q : Q, ∫ y, f y * h (centralQuotientConjugation F q y) ∂μ.measure ∂ν) :
    IsConjugationInvariant D := by
  apply (isConjugationInvariant_iff D).mpr
  intro g f
  let e := conjugationHomeomorph g
  let k : Q := QuotientGroup.mk g
  have hk (y : A) : centralQuotientConjugation F k y = e y := rfl
  have he := pairingHaarPreservation B μ.measure hB g
  let γ := centralQuotientConjugation F (A := A)
  let φ (q : Q) := ∫ y, f y * h (γ q y) ∂μ.measure
  have hEq (q : Q) :
      (∫ y, pullback e f y * h (γ q y) ∂μ.measure) = φ (q * k⁻¹) := by
    unfold φ
    rw [← he.integral_comp e.measurableEmbedding (fun y => f y * h (γ (q * k⁻¹) y))]
    apply integral_congr_ae
    filter_upwards with y
    change f (e y) * h (γ q y) = f (e y) * h (γ (q * k⁻¹) (e y))
    rw [← hk, ← show γ ((q * k⁻¹) * k) y = γ (q * k⁻¹) (γ k y) by rw [map_mul]; rfl,
      inv_mul_cancel_right]
  rw [hD (pullback e f), hD f]
  change (∫ q : Q, ∫ y, pullback e f y * h (γ q y) ∂μ.measure ∂ν) =
    ∫ q : Q, φ q ∂ν
  simp_rw [hEq]
  exact integral_mul_right_eq_self (μ := ν) φ k⁻¹

/-- Under the regular orbital bound in smaller algebras, a Fourier orbital density
for an elliptic regular source has local essential discriminant bounds at points
outside all central translates of nilpotents. -/
def EllipticFourierBoundOffCenterStatement
    (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
    (μ : AdditiveHaarMeasure A) (x : A) : Prop :=
  have := ‹BorelSpace (Aˣ ⧸ Subgroup.center Aˣ)›;
  have := ‹MeasurableSpace (Aˣ ⧸ Subgroup.center Aˣ)›;
  have := ‹IsSemisimpleRing A›;
  have := ‹CharZero F›;
  RegularOrbitalBoundsBelow.{u, v} F (finrank F A) →
  x ∈ regularSet F A → IsEllipticElement x →
  ∀ [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
    [BorelSpace (LeftQuotient (conjugationCentralizer x))]
    (μG : Measure Aˣ) [μG.IsHaarMeasure]
    (μH : Measure (conjugationCentralizer x)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (conjugationCentralizer x))),
    IsCompatible (conjugationCentralizer x) μG μH ν →
    ∀ (hconv : OrbitalIntegralConverges x ν) (θ : A → ℂ), LocallyIntegrable θ μ.measure →
      (∀ f : SchwartzBruhat A, distributionFourier ψ hB.isSymm hB.nondegenerate μ
        (orbitalDistribution x ν hconv) f = ∫ y, θ y * f y ∂μ.measure) →
      ∀ y : A, (∀ Z ∈ Subalgebra.center F A, ¬ IsNilpotent (y - Z)) →
        ∃ V : Set A, IsOpen V ∧ y ∈ V ∧
          ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z ∂μ.measure.restrict V, ‖θ z‖ * wη z ≤ C

set_option maxHeartbeats 1200000 in
theorem ellipticFourierBoundOffCenter
    (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
    (μ : AdditiveHaarMeasure A) (x : A) :
    EllipticFourierBoundOffCenterStatement F ψ B hB μ x := by
  classical
  intro ih hx hxEll _ _ μG _ μH _ _ ν hν hconv θ hθ hθD y hy
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : NormedRing A := BaseChange.finiteAlgebraNormedRing F A
  let : NormedAlgebra F A := BaseChange.finiteAlgebraNormedAlgebra F A
  have : IsUltrametricDist A := BaseChange.finiteAlgebraNormedRing_ultrametric F A
  have : ProperSpace A := FiniteDimensional.proper F A
  have : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  have : LocallyCompactSpace Aˣ := hval.locallyCompactSpace
  have : SecondCountableTopology Aˣ := hval.isEmbedding.secondCountableTopology
  have : TotallyDisconnectedSpace Aˣ := hval.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have : μG.IsMulRightInvariant := pairingUnitHaarUnimodularity F A B μG hB
  obtain ⟨K, hKc, hK, hyK, _⟩ := exists_compact_clopen (Filter.univ_mem : univ ∈ 𝓝 y)
  obtain ⟨ρ, hρ, hagree⟩ := ellipticOrbitalAveragingComparison lieAlgebraHoweFiniteness F A
    ψ B hB μ x hx hxEll μG μH ν hν hconv
  have : ρ.IsHaarMeasure := hρ
  have : ρ.IsMulRightInvariant := centralQuotientHaar_isMulRightInvariant μG ρ
  obtain ⟨g, m, hm, hg, havg⟩ := hagree K hKc
  obtain ⟨_, θ₀, hθ₀, hθ₀D⟩ := ellipticFourierAveraging F A ρ ψ B hB μ x hx hxEll g hg
  let θA := hθ₀.aestronglyMeasurable.mk θ₀
  have hθAm : Measurable θA := hθ₀.aestronglyMeasurable.measurable_mk
  have hθA : LocallyIntegrable θA μ.measure := hθ₀.congr hθ₀.aestronglyMeasurable.ae_eq_mk
  let D := integralDensityDistribution μ.measure θA hθA
  let h := pairingFourierSB ψ hB.isSymm hB.nondegenerate μ g
  have hD (f : SchwartzBruhat A) : D f =
      ∫ q : Q, ∫ z, f z * h (centralQuotientConjugation F q z) ∂μ.measure ∂ρ := by
    change (∫ z, θA z * f z ∂μ.measure) = _
    rw [hθ₀D f]
    exact integral_congr_ae (hθ₀.aestronglyMeasurable.ae_eq_mk.mono fun z hz =>
      congrArg (· * f z) hz.symm)
  have hInvD := isConjugationInvariant_of_average F μ B hB ρ h D hD
  obtain ⟨S, hSS, hCss, hDim, U, hUne, hU, hΩ, hyΩ, hOpen, hInv, hInj, hTransport⟩ :=
    lieSemisimpleSliceNeighborhood F A y hy
  let C := Subalgebra.centralizer F (Set.singleton S)
  have : IsSemisimpleRing C := hCss
  have : IsModuleTopology F C := isModuleTopology_submodule C.toSubmodule
  let : MeasurableSpace Cˣ := borel Cˣ
  have : BorelSpace Cˣ := ⟨rfl⟩
  have : SecondCountableTopology C := IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology U := IsEmbedding.subtypeVal.secondCountableTopology
  have : ProperSpace C := FiniteDimensional.proper F C
  have : LocallyCompactSpace U := hU.isOpen.locallyCompactSpace
  let μC : AdditiveHaarMeasure C := ⟨Measure.addHaar, inferInstance, inferInstance⟩
  let ξ := μC.measure.comap (Subtype.val : U → C)
  have : IsFiniteMeasureOnCompacts ξ :=
    IsFiniteMeasureOnCompacts.comap' μC.measure continuous_subtype_val
      hU.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  let L := traceFormPairing F C
  have hL : IsInvariantPairing L := isInvariantPairing_traceFormPairing
  have hCompl := isCompl_centralizer_range_adjoint hSS
  obtain ⟨P, hP⟩ := lieSliceVolumePushforward C U μ.measure μC.measure μG hval hU.isOpen
    (fun z hz => sup_range_eq_top_of_sliceIntertwiner hCompl z (hInj z hz))
  let p := lieConjugationOnSlice C U
  obtain ⟨T, hT, hTinv⟩ := exists_invariantSliceDistribution C U hInv hU.isOpen μ.measure μG
    μC.measure (pairingHaarPreservation B μ.measure hB) (pairingHaarPreservation L μC.measure hL)
    p (fun _ => rfl) P hP D hInvD
  let T₀ := T.comp (SchwartzBruhat.restrictClosed hU.isClosed)
  have hT₀ : IsConjugationInvariant T₀ := by
    apply (isConjugationInvariant_iff T₀).mpr
    intro u f
    change T (pullback (conjugationHomeomorphOn U hInv u)
      (SchwartzBruhat.restrictClosed hU.isClosed f)) = T (SchwartzBruhat.restrictClosed hU.isClosed f)
    rw [← Distribution.pushforward_apply, hTinv u]
  have hCclosed : IsClosed (C : Set A) := Submodule.closed_of_finiteDimensional C.toSubmodule
  obtain ⟨ω, hω, hSupp⟩ := sliceAverageFourierSupport C U ψ L hL μC μ.measure μG ρ h
    hCclosed hU hΩ.isClosed hOpen hInv hTransport P hP D T hD hT
  let ψF := distributionFourier ψ hL.isSymm hL.nondegenerate μC
  have hInvSupp : ψF T₀ ∈ invariantSupportedIn ω :=
    ⟨distributionFourier_isConjugationInvariant ψ hL μC hT₀, hSupp⟩
  have hwC : (adjointEtaWeight F : C → ℝ) =
      fun z => Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (adjointEta F z)) := by
    funext z
    exact congrArg Real.sqrt (absE_toReal_eq_residueNormalizedAbsoluteValue F (adjointEta F z))
  have hTwo : HasWeightedDensity μC.measure (adjointEtaWeight F) (ψF (ψF T₀)) := by
    rw [hwC]
    exact invariantFourierBoundFor F ψ L hL μC
      (fun E R hR => hwC ▸ ih C hDim ψ L hL μC E R hR) ω hω (ψF T₀) hInvSupp
  have hTdens : HasWeightedDensity μC.measure (adjointEtaWeight F) T₀ :=
    hasWeightedDensity_of_fourier_fourier ψ hL.isSymm hL.nondegenerate μC
      (adjointEtaWeight F) (adjointEtaWeight_neg F) T₀ hTwo
  obtain ⟨k, _, ⟨z, hz, rfl⟩, hky⟩ := mem_conjugationSaturation_iff.mp hyΩ
  let q : Aˣ × U := (k, ⟨z, hz⟩)
  obtain ⟨V, hV, hyV, C₀, hC₀, hVb⟩ :=
    sliceWeightedDensity S U μ.measure μG μC.measure θA hθAm hθA hU hΩ.isOpen hCompl hInj
      P hP D T hT (fun _ => rfl) hTdens q
  have hyV' : y ∈ V := hky ▸ hyV
  let θ' (a : A) := (m : ℂ) * θ a
  have hθ' : LocallyIntegrable θ' μ.measure := hθ.smul (m : ℂ)
  have hcmp : θA =ᵐ[μ.measure.restrict K] θ' :=
    Distribution.ae_eq_of_density_eq_on_open hK.isOpen hθA hθ' (fun f hf => by
      change D f = _
      rw [hD, havg f hf, hθD f, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ => (mul_assoc _ _ _).symm))
  refine ⟨V ∩ K, hV.inter hK.isOpen, ⟨hyV', hyK⟩, C₀ / m,
    div_nonneg hC₀ hm.le, ?_⟩
  filter_upwards [hcmp.filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl)),
    hVb.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))] with a he hb
  rw [he, show θ' a = (m : ℂ) * θ a from rfl, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hm.le, mul_assoc] at hb
  exact (le_div_iff₀ hm).2 (by simpa only [mul_comm] using hb)

end Langlands.HarmonicAnalysis.UnitConjugation
