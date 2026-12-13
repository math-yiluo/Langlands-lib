import Langlands.HarmonicAnalysis.UnitConjugation.OrbitalFourierBoundAnnuli
import Langlands.HarmonicAnalysis.UnitConjugation.ScaledSubgroupOrbitalFourierFamily
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupFourierStabilityFromOffCone

/-! # Weighted subgroup orbital bounds from Cartan annuli -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Filter Function MeasureTheory Module QuotientIntegration Set _root_.Topology
open Hecke.TestFunction (pullback)
open LinearHaarScaling.Internal (absE)

universe u v

section Density

variable {A : Type v} [TopologicalSpace A] [T2Space A] [LocallyCompactSpace A]
  [TotallyDisconnectedSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]

private theorem ae_density_comp_of_test_pullback {μ : Measure A} (e : A ≃ₜ A)
    (he : MeasurePreserving e μ μ) {θ : A → ℂ} (hθ : LocallyIntegrable θ μ) (c : ℂ)
    (h : ∀ f : SchwartzBruhat A, (∫ y, θ y * pullback e.symm f y ∂μ) = c * ∫ y, θ y * f y ∂μ) :
    θ ∘ e =ᵐ[μ] fun y => c * θ y := by
  have hLoc : LocallyIntegrable (θ ∘ e) μ := (locallyIntegrable_map_homeomorph e).mp (he.map_eq.symm ▸ hθ)
  have hc : LocallyIntegrable (fun y => c * θ y) μ := hθ.smul c
  have hEq := Distribution.ae_eq_of_density_eq_on_open isOpen_univ hLoc hc (fun f _ => by
    calc
      (∫ y, (θ ∘ e) y * f y ∂μ) = ∫ y, θ (e y) * pullback e.symm f (e y) ∂μ := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro y
        change θ (e y) * f y = θ (e y) * f (e.symm (e y))
        rw [e.symm_apply_apply]
      _ = ∫ y, θ y * pullback e.symm f y ∂μ :=
        he.integral_comp e.measurableEmbedding (fun y => θ y * pullback e.symm f y)
      _ = c * ∫ y, θ y * f y ∂μ := h f
      _ = ∫ y, c * θ y * f y ∂μ := by simp only [mul_assoc, integral_const_mul])
  simpa only [Measure.restrict_univ] using hEq

end Density

section Orbital

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
  [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]

local notation "wη" => adjointEtaWeight F

variable {F}

omit [MeasurableSpace Aˣ] [BorelSpace Aˣ] in
private theorem pairingFourierSB_translate (ψ : UnitaryAdditiveCharacter F)
    {B : LinearMap.BilinForm F A} (hB : IsInvariantPairing B) (μ : AdditiveHaarMeasure A)
    (z y : A) (f : SchwartzBruhat A) :
    pairingFourierSB ψ hB.isSymm hB.nondegenerate μ (translateTest (-z) f) y =
      ψ.complex (B y z) * pairingFourierSB ψ hB.isSymm hB.nondegenerate μ f y := by
  let e := Homeomorph.addRight z
  have he : MeasurePreserving e μ.measure μ.measure := measurePreserving_add_right μ.measure z
  rw [pairingFourierSB_apply, pairingFourierSB_apply, ← integral_const_mul]
  rw [← he.integral_comp e.measurableEmbedding
    (fun t => (ψ (B y t) : ℂ) * translateTest (-z) f t)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  change ψ.complex (B y (t + z)) * f (t + z + -z) =
    ψ.complex (B y z) * (ψ.complex (B y t) * f t)
  rw [add_neg_cancel_right, map_add, AddChar.map_add_eq_mul]
  ac_rfl

variable (x : A) [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
  [BorelSpace (LeftQuotient (conjugationCentralizer x))]
  (ν : Measure (LeftQuotient (conjugationCentralizer x))) (hconv : OrbitalIntegralConverges x ν)

variable (Γ : Subgroup Aˣ)

/-- The norm of an orbital Fourier density after weighting by the
absolute discriminant is invariant almost everywhere under subgroup conjugation
and each central translation. -/
def SubgroupOrbitalFourierWeightCovariance (ψ : UnitaryAdditiveCharacter F)
    (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B) (μ : AdditiveHaarMeasure A)
    (μG : Measure Aˣ) (μH : Measure (conjugationCentralizer x)) [μH.IsMulRightInvariant]
    (θ : A → ℂ) : Prop :=
  have := ‹BorelSpace Aˣ›
  have := ‹BorelSpace (LeftQuotient (conjugationCentralizer x))›
  Γ.Normal → IsOpen (Γ : Set Aˣ) →
  IsCompatible (conjugationCentralizer x) μG μH ν → LocallyIntegrable θ μ.measure →
  (∀ f : SchwartzBruhat A, distributionFourier ψ hB.isSymm hB.nondegenerate μ
    (subgroupOrbitalDistribution x Γ ν hconv) f = ∫ y, θ y * f y ∂μ.measure) →
  (∀ g : Aˣ, g ∈ Γ → ∀ᵐ y ∂μ.measure,
    ‖θ (conjugationHomeomorph g y)‖ * wη (conjugationHomeomorph g y) = ‖θ y‖ * wη y) ∧
  (∀ z ∈ Subalgebra.center F A, ∀ᵐ y ∂μ.measure,
    ‖θ (y + z)‖ * wη (y + z) = ‖θ y‖ * wη y)

set_option maxHeartbeats 850000 in
theorem subgroupOrbitalFourierWeightCovariance (ψ : UnitaryAdditiveCharacter F)
    (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B) (μ : AdditiveHaarMeasure A)
    (μG : Measure Aˣ) (μH : Measure (conjugationCentralizer x)) [μH.IsMulRightInvariant]
    (θ : A → ℂ) : SubgroupOrbitalFourierWeightCovariance x ν hconv Γ ψ B hB μ μG μH θ := by
  intro hN hΓ hν hθ hD
  have : T2Space F := LocalFieldTopology.t2Space F
  have : TotallyDisconnectedSpace F := LocalFieldTopology.totallyDisconnectedSpace F
  have : T2Space A := t2Space_of_finiteDimensional F A
  have : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  have : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  have : TotallyDisconnectedSpace A :=
    (finiteDimensionalCoordinates F A).toHomeomorph.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let D := distributionFourier ψ hB.isSymm hB.nondegenerate μ (subgroupOrbitalDistribution x Γ ν hconv)
  have hinv := distributionFourier_isSubgroupConjugationInvariant ψ hB μ
    (subgroupOrbitalDistribution_mem_subgroupInvariantSupportedIn_of_isCompatible x Γ hΓ μG μH ν hν hconv).1
  constructor
  · intro g hg
    let e := conjugationHomeomorph g
    have he := pairingHaarPreservation B μ.measure hB g
    have hes : e.symm = conjugationHomeomorph g⁻¹ :=
      Homeomorph.ext (conjugationHomeomorph_symm g)
    have h := ae_density_comp_of_test_pullback e he hθ 1 (fun f => by
      rw [hes, ← hD, ← hD, one_mul]
      exact (isSubgroupConjugationInvariant_iff Γ D).mp hinv g⁻¹ (Γ.inv_mem hg) f)
    filter_upwards [h] with y hy
    change θ (conjugationHomeomorph g y) = 1 * θ y at hy
    rw [hy, one_mul]
    simp only [adjointEtaWeight, conjugationHomeomorph_apply, adjointEta_conj]
  · intro z hz
    let e := Homeomorph.addRight z
    let c := ψ.complex (B x z)
    have he : MeasurePreserving e μ.measure μ.measure := measurePreserving_add_right μ.measure z
    have hcZ (q : LeftQuotient (conjugationCentralizer x)) : B (orbitalPoint x q) z = B x z := by
      induction q using Quotient.inductionOn with
      | h g =>
        change B (((g⁻¹ : Aˣ) : A) * x * (g : A)) z = B x z
        have hz' : (((g⁻¹ : Aˣ) : A) * z * (g : A)) = z := by
          rw [mul_assoc, ← (Subalgebra.mem_center_iff.mp hz) (g : A),
            ← mul_assoc, Units.inv_mul, one_mul]
        simpa only [inv_inv, hz'] using hB.conj_invariant g⁻¹ x z
    have hTranslate (f : SchwartzBruhat A) : D (translateTest (-z) f) = c * D f := by
      simp only [D, distributionFourier_apply, subgroupOrbitalDistribution_apply, orbitalIntegrand_eq_comp_orbitalPoint]
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro q
      change pairingFourierSB ψ hB.isSymm hB.nondegenerate μ (translateTest (-z) f) (orbitalPoint x q) = _
      rw [pairingFourierSB_translate ψ hB μ, hcZ]
      rfl
    have h : θ ∘ e =ᵐ[μ.measure] fun a => c * θ a :=
      ae_density_comp_of_test_pullback e he hθ c (fun f => by
        rw [← hD, ← hD]
        exact hTranslate f)
    filter_upwards [h] with y hy
    change θ (y + z) = c * θ y at hy
    rw [hy, norm_mul, show ‖c‖ = 1 from ψ.norm_complex _, one_mul]
    have hη : adjointEta F (y + z) = adjointEta F y := by
      unfold adjointEta
      rw [adjointEndomorphism_add_central (F := F) (Subalgebra.mem_center_iff.mp hz)]
    rw [adjointEtaWeight, adjointEtaWeight, hη]

end Orbital

open FourierRegularityReduction FourierBoundReduction
open LinearHaarScaling.Internal (absE absE_ne_zero absE_ne_top)
open scoped ENNReal NNReal

section EssentialBounds

variable {X : Type v} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

omit [BorelSpace X] in
private theorem exists_open_essential_bound_around_compact {μ : Measure X} {P : Set X}
    (hP : IsCompact P) (k : X → ℝ)
    (h : ∀ y ∈ P, ∃ U : Set X, IsOpen U ∧ y ∈ U ∧
      ∃ c : ℝ, 0 ≤ c ∧ ∀ᵐ z ∂μ.restrict U, k z ≤ c) :
    ∃ U : Set X, IsOpen U ∧ P ⊆ U ∧ ∃ c : ℝ, 0 ≤ c ∧ ∀ᵐ z ∂μ.restrict U, k z ≤ c := by
  classical
  choose U hU hMem C hC₀ hC using fun y : P => h y y.property
  obtain ⟨s,hs⟩ := hP.elim_finite_subcover U hU (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hMem _⟩)
  refine ⟨⋃ i ∈ s, U i, isOpen_iUnion (fun i => isOpen_iUnion fun _ => hU i), hs,
    ∑ i ∈ s, C i, Finset.sum_nonneg (fun i _ => hC₀ i), ?_⟩
  apply (ae_restrict_biUnion_finset_iff U s (fun z => k z ≤ ∑ i ∈ s, C i)).mpr
  intro i hi
  exact (hC i).mono fun _ hz => hz.trans (Finset.single_le_sum (fun j _ => hC₀ j) hi)

private theorem ae_restrict_homeomorph_image {μ : Measure X} (e : X ≃ₜ X)
    (he : μ ≪ μ.map e) {U : Set X} (hU : IsOpen U) {p : X → Prop}
    (h : ∀ᵐ y ∂μ.restrict U, p (e y)) : ∀ᵐ z ∂μ.restrict (e '' U), p z := by
  apply (he.restrict (e '' U)).ae_le
  rw [Measure.restrict_map e.continuous.measurable (e.isOpenMap _ hU).measurableSet,
    Set.preimage_image_eq _ e.injective]
  exact e.measurableEmbedding.ae_map_iff.mpr h

end EssentialBounds

section LocalField

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]

local notation "wη" => adjointEtaWeight F

omit [CharZero F] [IsSemisimpleRing A] [TopologicalSpace A] [IsModuleTopology F A]
  [IsTopologicalRing A] [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] in
private theorem adjointEtaWeight_smul (s : F) (a : A) :
    wη (s • a) = Real.sqrt ((LocalField.residueNormalizedAbsoluteValue F s) ^
      (finrank F A - lieAlgebraRank F A)) * wη a := by
  simp only [adjointEtaWeight, absE_toReal_eq_residueNormalizedAbsoluteValue,
    adjointEta_smul, map_mul, map_pow]
  exact Real.sqrt_mul (pow_nonneg ((LocalField.residueNormalizedAbsoluteValue F).nonneg s) _) _

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] [IsSemisimpleRing A] [FiniteDimensional F A] [IsModuleTopology F A]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] in
private theorem conjugation_add_center_smul (g : Aˣ) (z : A) (hz : z ∈ Subalgebra.center F A)
    (s : F) (x : A) : conjugationHomeomorph g (s • x + z) =
      s • conjugationHomeomorph g x + z := by
  have he : (g : A) * z = z * (g : A) := Subalgebra.mem_center_iff.mp hz g.val
  simp only [conjugationHomeomorph_apply, mul_add, add_mul, he, mul_smul_comm,
    smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] [IsSemisimpleRing A] [FiniteDimensional F A] [IsModuleTopology F A]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] in
theorem subgroupAnnulusCover (Γ : Subgroup Aˣ) [Γ.Normal] [Γ.FiniteIndex] (P : Set A)
    (hP : IsCompact P) (hOff : ∀ y ∈ P, ∀ z ∈ Subalgebra.center F A, ¬ IsNilpotent (y - z)) :
    ∃ V : Set A, IsCompact V ∧ (∀ y ∈ V, ∀ z ∈ Subalgebra.center F A, ¬ IsNilpotent (y - z)) ∧
      ∀ g : Aˣ, ∀ x ∈ P, ∃ v ∈ V, ∃ k : Γ, ∀ s : F, ∀ z ∈ Subalgebra.center F A,
        conjugationHomeomorph g (s • x + z) = conjugationHomeomorph k.val (s • v + z) := by
  let V := ⋃ q : Aˣ ⧸ Γ, conjugationHomeomorph q.out '' P
  refine ⟨V, isCompact_iUnion (fun q => hP.image (conjugationHomeomorph q.out).continuous), ?_, ?_⟩
  · intro y hy z hz hn
    obtain ⟨q, x, hx, rfl⟩ := mem_iUnion.mp hy
    apply hOff x hx z hz
    have he : conjugationHomeomorph q.out (x - z) = conjugationHomeomorph q.out x - z := by
      simpa only [one_smul, sub_eq_add_neg] using
        conjugation_add_center_smul F q.out (-z) ((Subalgebra.center F A).neg_mem hz) 1 x
    rw [← he] at hn
    apply isNilpotent_of_mem_conjugationSaturation hn
    exact mem_conjugationSaturation_iff.mpr ⟨q.out⁻¹, _, rfl, by
      change conjugationHomeomorph q.out⁻¹ (conjugationHomeomorph q.out (x - z)) = x - z
      rw [← conjugationHomeomorph_mul, inv_mul_cancel]; simp [conjugationHomeomorph_apply]⟩
  · intro g x hx
    let q : Aˣ ⧸ Γ := QuotientGroup.mk g
    have hq : (QuotientGroup.mk q.out : Aˣ ⧸ Γ) = q := Quotient.out_eq q
    have hmem : g * q.out⁻¹ ∈ Γ := by
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' Γ (g * q.out⁻¹) = 1
      rw [map_mul, map_inv]
      change q * (QuotientGroup.mk q.out)⁻¹ = 1
      rw [hq, mul_inv_cancel]
    refine ⟨_, mem_iUnion.mpr ⟨q, x, hx, rfl⟩, ⟨g * q.out⁻¹, hmem⟩, fun s z hz => ?_⟩
    change _ = conjugationHomeomorph (g * q.out⁻¹) _
    rw [← conjugation_add_center_smul F q.out z hz, ← conjugationHomeomorph_mul, inv_mul_cancel_right]

variable (x : A) [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
  [BorelSpace (LeftQuotient (conjugationCentralizer x))]
  (ν : Measure (LeftQuotient (conjugationCentralizer x))) (hconv : OrbitalIntegralConverges x ν)
variable (Γ : Subgroup Aˣ)

/-- For a noncommutative semisimple algebra, the local essential bounds off the
central nilpotent translates for all regular subgroup orbital Fourier densities imply the
compact weighted density bound for a regular orbit. -/
def SubgroupOrbitalFourierBoundFromAnnuli (ψ : UnitaryAdditiveCharacter F)
    (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B) (μ : AdditiveHaarMeasure A)
    (μG : Measure Aˣ) (μH : Measure (conjugationCentralizer x)) [μH.IsMulRightInvariant]
    (θ : A → ℂ) : Prop :=
  have := ‹IsSemisimpleRing A›
  have := ‹CharZero F›
  have := ‹BorelSpace Aˣ›
  have := ‹BorelSpace (LeftQuotient (conjugationCentralizer x))›
  IsOpen (Γ : Set Aˣ) → Γ.FiniteIndex → commutator Aˣ ≤ Γ →
  (∃ a b : A, a * b ≠ b * a) → x ∈ regularSet F A → μG.IsHaarMeasure → μH.IsHaarMeasure →
  IsCompatible (conjugationCentralizer x) μG μH ν → LocallyIntegrable θ μ.measure →
  (∀ f : SchwartzBruhat A, distributionFourier ψ hB.isSymm hB.nondegenerate μ
    (subgroupOrbitalDistribution x Γ ν hconv) f = ∫ y, θ y * f y ∂μ.measure) →
  (∀ R ∈ regularSubgroupOrbitals F Γ (univ : Set A), ∀ ϑ : A → ℂ, LocallyIntegrable ϑ μ.measure →
    (∀ f : SchwartzBruhat A, distributionFourier ψ hB.isSymm hB.nondegenerate μ R f =
      ∫ y, ϑ y * f y ∂μ.measure) → LocalWeightedBoundsAwayFromCentralNilpotents F μ.measure ϑ) →
  HasWeightedDensity μ.measure wη (distributionFourier ψ hB.isSymm hB.nondegenerate μ
    (subgroupOrbitalDistribution x Γ ν hconv))

set_option maxHeartbeats 2700000 in
theorem subgroupOrbitalFourierBoundFromAnnuli (ψ : UnitaryAdditiveCharacter F)
    (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B) (μ : AdditiveHaarMeasure A)
    (μG : Measure Aˣ) (μH : Measure (conjugationCentralizer x)) [μH.IsMulRightInvariant]
    (θ : A → ℂ) : SubgroupOrbitalFourierBoundFromAnnuli F x ν hconv Γ ψ B hB μ μG μH θ := by
  classical
  intro hΓ hfin hcomm hNoncomm hx _ _ hν hθ hθTest hOff
  let : Γ.Normal := Subgroup.Normal.of_commutator_le _ hcomm
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : NormedRing A := BaseChange.finiteAlgebraNormedRing F A
  let : NormedAlgebra F A := BaseChange.finiteAlgebraNormedAlgebra F A
  have : ProperSpace A := FiniteDimensional.proper F A
  have : CompactOpenExhaustion A := compactOpenExhaustion_of_finiteDimensional F A
  have : T2Space F := LocalFieldTopology.t2Space F
  have : TotallyDisconnectedSpace F := LocalFieldTopology.totallyDisconnectedSpace F
  have : TotallyDisconnectedSpace A :=
    (finiteDimensionalCoordinates F A).toHomeomorph.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have hCov := subgroupOrbitalFourierWeightCovariance x ν hconv Γ ψ B hB μ μG μH θ inferInstance hΓ hν hθ hθTest
  let O := subgroupOrbitalDistribution x Γ ν hconv
  let H := distributionFourier ψ hB.isSymm hB.nondegenerate μ
  let β := μ.measure
  have hxw : 0 < wη x := Real.sqrt_pos.mpr (ENNReal.toReal_pos (absE_ne_zero hx) (absE_ne_top _))
  let S := Metric.closedBall (0 : F) 1
  let I := {s : Fˣ // (s : F) ∈ S}
  let χ (s : Fˣ) (y : A) := θ (s • y)
  have hχ (s : Fˣ) : LocallyIntegrable (χ s) β := locallyIntegrable_smulArgument μ s hθ
  have hχT (s : Fˣ) (f : SchwartzBruhat A) : H (dilateDistribution s O) f = ∫ y, χ s y * f y ∂β :=
    fourierDilationDensity ψ hB.isSymm hB.nondegenerate μ s O θ hθTest f
  let N (s : I) := normalizedDilatedSubgroupOrbital x ν hconv Γ s.val
  let a (s : I) := wη ((s.val : F) • x)
  let ρ (s : I) (y : A) : ℂ := a s • χ s.val y
  have hρ (s : I) : LocallyIntegrable (ρ s) β := (hχ s.val).smul (a s)
  have hρT (s : I) (f : SchwartzBruhat A) : H (N s) f = ∫ y, ρ s y * f y ∂β := by
    change H (a s • dilateDistribution s.val O) f = _
    rw [LinearMap.map_smul_of_tower, LinearMap.smul_apply, hχT, ← integral_smul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => (smul_mul_assoc (a s) (χ s.val y) (f y)).symm
  have hχOff (s : I) : LocalWeightedBoundsAwayFromCentralNilpotents F β (χ s.val) := by
    have hmem := dilateDistribution_mem_regularSubgroupOrbitals x ν hconv Γ hΓ hx s.val μG μH hν
    obtain ⟨z,hz,_,mQ,bQ,μG',hμG',μH',hμH',hμH'R,ν',hν',hConv',hr⟩ := hmem
    apply hOff (dilateDistribution s.val O) ?_ (χ s.val) (hχ s.val) (hχT s.val)
    exact ⟨z,hz,mem_univ _,mQ,bQ,μG',hμG',μH',hμH',hμH'R,ν',hν',hConv',hr⟩
  have hρOff (s : I) : LocalWeightedBoundsAwayFromCentralNilpotents F β (ρ s) := by
    intro y hy
    obtain ⟨U,hU,hyU,c,hc,hBnd⟩ := hχOff s y hy
    have ha : 0 ≤ a s := adjointEtaWeight_nonneg F _
    refine ⟨U,hU,hyU,a s * c,mul_nonneg ha hc,?_⟩
    filter_upwards [hBnd] with z hz
    change ‖a s • χ s.val z‖ * wη z ≤ _
    rw [norm_smul, Real.norm_of_nonneg ha, mul_assoc]
    exact mul_le_mul_of_nonneg_left hz ha
  have hEssential : ∀ K : Set A, IsCompact K → ∃ C : ℝ, ∀ᵐ y ∂β.restrict K, ‖θ y‖ * wη y ≤ C := by
    intro K hK
    obtain ⟨p,hp₀,hp⟩ := NormedField.exists_norm_lt_one F
    let π := Units.mk0 p (norm_pos_iff.mp hp₀)
    obtain ⟨P₀,hP₀,hPoff₀,hCover⟩ := cartanAnnulusCover F π K hp hK hNoncomm
    obtain ⟨P,hP,hPoff,hRef⟩ := subgroupAnnulusCover F Γ P₀ hP₀ hPoff₀
    obtain ⟨L,hL,hLo,hPL⟩ := CompactOpenExhaustion.exists_superset P hP
    let U : Set A := L
    have hU : IsCompact U := hL
    have hUo : IsOpen U := hLo
    have hPU : P ⊆ U := hPL
    obtain ⟨n,j,b,M,hM,hb,hExpansion⟩ :=
      exists_scaled_subgroup_orbital_fourier_expansion x ν hconv μG μH ψ B hB.isSymm hB.nondegenerate
        μ Γ S U hΓ hfin hcomm hx inferInstance inferInstance hν (isCompact_closedBall _ _) hU
    have hNb (i : Fin n) : ∃ V : Set A, IsOpen V ∧ P ⊆ V ∧ ∃ c : ℝ, 0 ≤ c ∧
        ∀ᵐ y ∂β.restrict V, ‖ρ (j i) y‖ * wη y ≤ c :=
      exists_open_essential_bound_around_compact hP _ (fun y hy => hρOff (j i) y (hPoff y hy))
    choose V hV hPV c hc hcV using hNb
    let W := U ∩ ⋂ i, V i
    have hWo : IsOpen W := hUo.inter (isOpen_iInter_of_finite hV)
    have hPW : P ⊆ W := fun y hy => ⟨hPU hy,mem_iInter.mpr fun i => hPV i hy⟩
    have hWV (i : Fin n) : W ⊆ V i := fun y hy => mem_iInter.mp hy.2 i
    let C₀ := ∑ i, M * c i
    have hρW (s : I) : ∀ᵐ y ∂β.restrict W, ‖ρ s y‖ * wη y ≤ C₀ := by
      let r (y : A) := ∑ i, b s i * ρ (j i) y
      have hr : LocallyIntegrable r β := locallyIntegrable_finsetSum Finset.univ
        (fun i _ => show LocallyIntegrable (fun y => b s i • ρ (j i) y) β from (hρ (j i)).smul (b s i))
      have hrEq : ρ s =ᵐ[β.restrict U] r := by
        apply Distribution.ae_eq_of_density_eq_on_open hUo (hρ s) hr
        intro f hf
        have hInt (i : Fin n) : Integrable (fun y => b s i * (ρ (j i) y * f y)) β :=
          ((hρ (j i)).integrable_smul_right_of_hasCompactSupport f.continuous f.hasCompactSupport).const_mul _
        calc
          (∫ y, ρ s y * f y ∂β) = H (N s) f := (hρT s f).symm
          _ = ∑ i, b s i * H (N (j i)) f := hExpansion s f hf
          _ = ∑ i, b s i * (∫ y, ρ (j i) y * f y ∂β) := by simp only [hρT]
          _ = ∫ y, ∑ i, b s i * (ρ (j i) y * f y) ∂β := by
            rw [integral_finsetSum _ (fun i _ => hInt i)]
            simp only [integral_const_mul]
          _ = ∫ y, r y * f y ∂β := by
            apply integral_congr_ae
            exact Eventually.of_forall fun y => by simp only [r, Finset.sum_mul, mul_assoc]
      have hAll : ∀ᵐ y ∂β.restrict W, ∀ i, ‖ρ (j i) y‖ * wη y ≤ c i :=
        ae_all_iff.mpr fun i => ae_mono (Measure.restrict_mono (hWV i) le_rfl) (hcV i)
      filter_upwards [ae_mono (Measure.restrict_mono (inter_subset_left : W ⊆ U) le_rfl) hrEq,hAll] with y hy hyAll
      rw [hy]
      calc
        ‖r y‖ * wη y ≤ (∑ i, ‖b s i * ρ (j i) y‖) * wη y :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (adjointEtaWeight_nonneg F _)
        _ = ∑ i, ‖b s i‖ * (‖ρ (j i) y‖ * wη y) := by simp only [Finset.sum_mul, norm_mul, mul_assoc]
        _ ≤ C₀ := Finset.sum_le_sum fun i _ => mul_le_mul (hb s i) (hyAll i)
          (mul_nonneg (norm_nonneg _) (adjointEtaWeight_nonneg F _)) hM
    let scale (s : I) : A ≃ₜ A := Homeomorph.smul s.val
    let w (y : A) := ‖θ y‖ * wη y
    let C := C₀ / wη x
    have hScale (s : I) : ∀ᵐ y ∂β.restrict (scale s '' W), w y ≤ C := by
      have hsAC : β ≪ β.map (scale s) := by
        change μ.measure ≪ μ.measure.map (Homeomorph.smul s.val)
        rw [map_smul_addHaar μ s.val]
        exact Measure.absolutelyContinuous_smul (ENNReal.coe_ne_zero.mpr
          (inv_ne_zero (pow_ne_zero _ distribHaarChar_pos.ne')))
      apply ae_restrict_homeomorph_image (scale s) hsAC hWo
      filter_upwards [hρW s] with y hy
      have heq : ‖ρ s y‖ * wη y = wη x * w (scale s y) := by
        change ‖wη ((s.val : F) • x) • χ s.val y‖ * wη y =
          wη x * (‖χ s.val y‖ * wη ((s.val : F) • y))
        rw [norm_smul, Real.norm_of_nonneg (adjointEtaWeight_nonneg F _)]
        rw [adjointEtaWeight_smul F (s.val : F) x, adjointEtaWeight_smul F (s.val : F) y]
        ring
      rw [heq, mul_comm (wη x)] at hy
      exact (le_div_iff₀ hxw).mpr hy
    let J := I × (Subalgebra.center F A × Γ)
    let E (i : J) := conjugationHomeomorph i.2.2.val ''
      (Homeomorph.addRight (i.2.1 : A) '' (scale i.1 '' W))
    have hEo (i : J) : IsOpen (E i) := (conjugationHomeomorph i.2.2.val).isOpenMap _
      ((Homeomorph.addRight (i.2.1 : A)).isOpenMap _ ((scale i.1).isOpenMap _ hWo))
    have hEC (i : J) : ∀ᵐ y ∂β.restrict (E i), w y ≤ C := by
      let T := Homeomorph.addRight (i.2.1 : A)
      let G := conjugationHomeomorph i.2.2.val
      have hTo := (scale i.1).isOpenMap _ hWo
      have hT : MeasurePreserving T β β := measurePreserving_add_right β _
      have hG : MeasurePreserving G β β := pairingHaarPreservation B β hB _
      have hTAC : β ≪ β.map T := by rw [hT.map_eq]
      have hGAC : β ≪ β.map G := by rw [hG.map_eq]
      have hBndT : ∀ᵐ y ∂β.restrict (T '' (scale i.1 '' W)), w y ≤ C := by
        apply ae_restrict_homeomorph_image T hTAC hTo
        filter_upwards [hScale i.1,ae_restrict_of_ae (hCov.2 i.2.1 i.2.1.property)] with y hy hy'
        exact hy'.le.trans hy
      change ∀ᵐ y ∂β.restrict (G '' (T '' (scale i.1 '' W))), w y ≤ C
      apply ae_restrict_homeomorph_image G hGAC (T.isOpenMap _ hTo)
      filter_upwards [hBndT,ae_restrict_of_ae (hCov.1 i.2.2.val i.2.2.property)] with y hy hy'
      exact hy'.le.trans hy
    have hKsub : K ∩ regularSet F A ⊆ ⋃ i, E i := by
      intro y hy
      obtain ⟨s,hs,v,hv,z,hz,g,rfl⟩ := hCover y hy.1 hy.2
      let s₀ : I := ⟨s,Metric.mem_closedBall.mpr (by simpa using hs)⟩
      obtain ⟨v', hv', k, hk⟩ := hRef g v hv
      rw [hk _ z hz]
      let i : J := (s₀,⟨z,hz⟩,k)
      apply mem_iUnion.mpr
      exact ⟨i,⟨_,⟨_,⟨v',hPW hv',rfl⟩,rfl⟩,rfl⟩⟩
    obtain ⟨T,hT,hTE⟩ := TopologicalSpace.isOpen_iUnion_countable E hEo
    have hBound : ∀ᵐ y ∂β.restrict (⋃ i, E i), w y ≤ C := by
      rw [← hTE]
      exact (ae_restrict_biUnion_iff E hT (fun y => w y ≤ C)).mpr (fun i _ => hEC i)
    refine ⟨C,?_⟩
    have hKreg : β.restrict K = β.restrict (K ∩ regularSet F A) := by
      apply Measure.restrict_congr_set
      filter_upwards [regularSetConull F A β] with y hy
      exact propext (by simp [hy])
    rw [hKreg]
    exact ae_mono (Measure.restrict_mono hKsub le_rfl) hBound
  obtain ⟨r,heq,hrBound⟩ := Distribution.exists_weightedDensityRepresentative β wη θ hEssential
  refine ⟨r,hθ.congr heq.symm,fun f => ?_,hrBound⟩
  rw [hθTest]
  apply integral_congr_ae
  filter_upwards [heq] with y hy
  rw [hy]

end LocalField

end Langlands.HarmonicAnalysis.UnitConjugation
