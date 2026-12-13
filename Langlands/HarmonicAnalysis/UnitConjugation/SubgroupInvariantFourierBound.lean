import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupOrbitalFourierBoundAnnuli
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupEllipticFourierBoundOffCenter
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupNonellipticFourierBound

/-! # The weighted Fourier estimate for subgroup-invariant distributions -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Filter Function MeasureTheory Module QuotientIntegration Set _root_.Topology
open FourierRegularityReduction FourierBoundReduction
open LinearHaarScaling.Internal (absE)

universe u v

section FixedAlgebra

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]

local notation "wη" => adjointEtaWeight F

omit [IsTopologicalRing A] [CharZero F] [IsSemisimpleRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] in
private theorem weightedFourierDensity_commutative (hComm : ∀ a b : A, a * b = b * a)
    (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
    (μ : AdditiveHaarMeasure A) (x : A) [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
    (ν : Measure (LeftQuotient (conjugationCentralizer x))) (hconv : OrbitalIntegralConverges x ν) :
    HasWeightedDensity μ.measure wη (distributionFourier ψ hB.isSymm hB.nondegenerate μ
      (orbitalDistribution x ν hconv)) := by
  have : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  have : T2Space A := t2Space_of_finiteDimensional F A
  have : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  let d := ν.real univ
  let θ (y : A) := d • ψ.complex (B x y)
  have hθ : Continuous θ := (ψ.continuous_complex.comp
    (IsModuleTopology.continuous_of_linearMap (B x))).const_smul d
  have hPt (q : LeftQuotient (conjugationCentralizer x)) : orbitalPoint x q = x := by
    induction q using Quotient.inductionOn with
    | h g =>
      change ((g⁻¹ : Aˣ) : A) * x * (g : A) = x
      rw [mul_assoc, hComm x (g : A), ← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨θ,hθ.locallyIntegrable,?_,?_⟩
  · intro f
    let fHat := pairingFourierSB ψ hB.isSymm hB.nondegenerate μ f
    calc
      _ = ∫ q, fHat (orbitalPoint x q) ∂ν := by
        simp only [distributionFourier_apply, orbitalDistribution_apply,
          orbitalIntegrand_eq_comp_orbitalPoint, Function.comp_apply, fHat]
      _ = d • fHat x := by simp only [hPt, integral_const, d]
      _ = d • ∫ y, ψ.complex (B x y) * f y ∂μ.measure := by
        simp only [fHat, pairingFourierSB_apply, UnitaryAdditiveCharacter.complex_apply]
      _ = ∫ y, θ y * f y ∂μ.measure := by
        rw [← integral_smul]
        apply integral_congr_ae
        exact Eventually.of_forall fun y => (smul_mul_assoc d (ψ.complex (B x y)) (f y)).symm
  · intro K hK
    have hw : Continuous (wη : A → ℝ) := by
      change Continuous (fun y : A => Real.sqrt (absE (adjointEta F y)).toReal)
      simp_rw [absE_toReal_eq_residueNormalizedAbsoluteValue]
      exact Real.continuous_sqrt.comp ((Plancherel.continuous_residueNormalizedAbsoluteValue F).comp
        (continuous_adjointEta F A))
    obtain ⟨C,hC⟩ := (hK.image hw).bddAbove
    refine ⟨‖d‖ * C, fun y hy => ?_⟩
    change ‖d • ψ.complex (B x y)‖ * wη y ≤ _
    rw [norm_smul, ψ.norm_complex, mul_one]
    exact mul_le_mul_of_nonneg_left (hC (mem_image_of_mem _ hy)) (norm_nonneg _)

omit [CharZero F] [IsSemisimpleRing A] [IsTopologicalRing A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ] in
private theorem localEssentialWeightBound_of_hasWeightedDensity
    (μ : AdditiveHaarMeasure A) (D : Distribution A) (hD : HasWeightedDensity μ.measure wη D)
    {θ : A → ℂ} (hθ : LocallyIntegrable θ μ.measure)
    (hTest : ∀ f : SchwartzBruhat A, D f = ∫ y, θ y * f y ∂μ.measure) :
    LocalWeightedBoundsAwayFromCentralNilpotents F μ.measure θ := by
  have : T2Space F := LocalFieldTopology.t2Space F
  have : TotallyDisconnectedSpace F := LocalFieldTopology.totallyDisconnectedSpace F
  have : T2Space A := t2Space_of_finiteDimensional F A
  have : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  have : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  have : TotallyDisconnectedSpace A :=
    (finiteDimensionalCoordinates F A).toHomeomorph.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  obtain ⟨r,hr,hR,hBound⟩ := hD
  have hEq : θ =ᵐ[μ.measure] r := by
    simpa only [Measure.restrict_univ] using
      Distribution.ae_eq_of_density_eq_on_open isOpen_univ hθ hr
        (fun f _ => (hTest f).symm.trans (hR f))
  intro x _
  obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds x
  have hx' : x ∈ interior K := mem_interior_iff_mem_nhds.mpr hx
  obtain ⟨C,hC⟩ := hBound K hK
  refine ⟨interior K,isOpen_interior,hx',max C 0,le_max_right _ _,?_⟩
  filter_upwards [ae_restrict_of_ae hEq,ae_restrict_mem isOpen_interior.measurableSet] with y hy hyK
  rw [hy]
  exact (hC y (interior_subset hyK)).trans (le_max_left _ _)

set_option maxHeartbeats 1500000 in
private theorem weightedRegularOrbitalBounds_step
    (Γ : Subgroup Aˣ) (hΓ : IsOpen (Γ : Set Aˣ)) (hfin : Γ.FiniteIndex)
    (hcomm : commutator Aˣ ≤ Γ)
    (ih : SubgroupOrbitalBoundsBelow.{u,v} F (finrank F A))
    (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A)
    (hB : IsInvariantPairing B) (μ : AdditiveHaarMeasure A)
    (D : Set A) (R : Distribution A) (hR : R ∈ regularSubgroupOrbitals F Γ D) :
    HasWeightedDensity μ.measure wη (distributionFourier ψ hB.isSymm hB.nondegenerate μ R) := by
  classical
  obtain ⟨x,hx,_,mQ,bQ,μG,hμG,μH,hμH,hμHR,ν,hν,hconv,rfl⟩ := hR
  let := mQ
  let := bQ
  let := hμG
  let := hμH
  let := hμHR
  by_cases hComm : ∀ a b : A, a * b = b * a
  · exact weightedFourierDensity_commutative F hComm ψ B hB μ x
      (ν.restrict (subgroupOrbitCell (conjugationCentralizer x) Γ)) (fun f => (hconv f).restrict)
  · push Not at hComm
    have hOff (R₀ : Distribution A) (h₀ : R₀ ∈ regularSubgroupOrbitals F Γ (univ : Set A))
        (ϑ : A → ℂ) (hϑ : LocallyIntegrable ϑ μ.measure)
        (hT : ∀ f : SchwartzBruhat A, distributionFourier ψ hB.isSymm hB.nondegenerate μ R₀ f =
          ∫ y, ϑ y * f y ∂μ.measure) : LocalWeightedBoundsAwayFromCentralNilpotents F μ.measure ϑ := by
      obtain ⟨z,hz,_,mZ,bZ,μG',hμG',μH',hμH',hμH'R,ν',hν',hconv',rfl⟩ := h₀
      let := mZ
      let := bZ
      let := hμG'
      let := hμH'
      let := hμH'R
      by_cases hEll : IsEllipticElement z
      · let : MeasurableSpace (Aˣ ⧸ Subgroup.center Aˣ) := borel _
        have : BorelSpace (Aˣ ⧸ Subgroup.center Aˣ) := ⟨rfl⟩
        exact subgroupEllipticFourierBoundOffCenter F ψ B hB μ z ih Γ hΓ hfin hcomm hz hEll μG' μH' ν' hν' hconv' ϑ hϑ hT
      · have hb := subgroupNonellipticFourierBound F ψ B hB μ z ih Γ hΓ hfin hcomm hz hEll μG' μH' ν' hν' hconv'
        exact localEssentialWeightBound_of_hasWeightedDensity F μ _ hb hϑ hT
    obtain ⟨θ,hθ,hθD⟩ := subgroupOrbitalFourierRegularityFromHowe subgroupCompactHoweFiniteness
      F A x hx Γ hΓ hfin hcomm ψ B hB μ μG μH ν hν hconv
    exact subgroupOrbitalFourierBoundFromAnnuli F x ν hconv Γ ψ B hB μ μG μH θ
      hΓ hfin hcomm hComm hx hμG hμH hν hθ hθD hOff

end FixedAlgebra

/-- The Fourier transform of a subgroup-invariant distribution supported in the
closed conjugation saturation of a compact set has a locally integrable density
bounded on compact sets after multiplication by the adjoint weight. -/
def SubgroupInvariantFourierBound : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A],
    letI := IsModuleTopology.isTopologicalRing F A
    ∀ Γ : Subgroup Aˣ, IsOpen (Γ : Set Aˣ) → Γ.FiniteIndex → commutator Aˣ ≤ Γ →
    ∀ (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
      (μ : AdditiveHaarMeasure A) (ω : Set A), IsCompact ω →
      ∀ T ∈ subgroupInvariantSupportedIn Γ ω,
        HasWeightedDensity μ.measure (adjointEtaWeight F)
          (distributionFourier ψ hB.isSymm hB.nondegenerate μ T)

theorem subgroupInvariantFourierBound : SubgroupInvariantFourierBound.{u,v} := by
  intro F _ _ _ _ _ A _ _ _ _ _ _ _ _ Γ hΓ hfin hcomm ψ B hB μ ω hω T hT
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  let : MeasurableSpace Aˣ := borel _
  have : BorelSpace Aˣ := ⟨rfl⟩
  have hBounds : ∀ n : ℕ, SubgroupOrbitalBoundsBelow.{u,v} F n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro C _ _ _ _ _ _ _ _ _ _ hDim J hJ hJfin hJcomm ψ₀ B₀ hB₀ μ₀ D R hR
      let : IsTopologicalRing C := IsModuleTopology.isTopologicalRing F C
      exact weightedRegularOrbitalBounds_step F J hJ hJfin hJcomm (ih (finrank F C) hDim)
        ψ₀ B₀ hB₀ μ₀ D R hR
  exact subgroupInvariantFourierBoundFor F Γ hΓ hfin hcomm ψ B hB μ
    (hBounds (finrank F A + 1) A (Nat.lt_succ_self _) Γ hΓ hfin hcomm ψ B hB μ) ω hω T hT

end Langlands.HarmonicAnalysis.UnitConjugation
