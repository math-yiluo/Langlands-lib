import Langlands.HarmonicAnalysis.UnitConjugation.CartanAnnulusCover
import Langlands.HarmonicAnalysis.UnitConjugation.OrbitalFourierWeightCovariance
import Langlands.HarmonicAnalysis.UnitConjugation.ScaledOrbitalFourierFamily
import Langlands.HarmonicAnalysis.UnitConjugation.FourierBoundReduction
import Langlands.HarmonicAnalysis.UnitConjugation.RegularSetConull

/-! # Extending weighted Fourier bounds from Cartan annuli -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Filter Function MeasureTheory Module QuotientIntegration Set _root_.Topology
open FourierRegularityReduction FourierBoundReduction
open LinearHaarScaling.Internal (absE absE_ne_zero absE_ne_top)
open scoped ENNReal NNReal

universe u v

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

/-- The discriminant-weighted essential bound on an open neighborhood of each
point outside the central nilpotent translates. -/
def LocalWeightedBoundsAwayFromCentralNilpotents (μ : Measure A) (θ : A → ℂ) : Prop :=
  ∀ y : A, (∀ z ∈ Subalgebra.center F A, ¬ IsNilpotent (y - z)) →
    ∃ U : Set A, IsOpen U ∧ y ∈ U ∧ ∃ c : ℝ, 0 ≤ c ∧
      ∀ᵐ t ∂μ.restrict U, ‖θ t‖ * wη t ≤ c

omit [CharZero F] [IsSemisimpleRing A] [TopologicalSpace A] [IsModuleTopology F A]
  [IsTopologicalRing A] [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] in
private theorem adjointEtaWeight_smul (s : F) (a : A) :
    wη (s • a) = Real.sqrt ((LocalField.residueNormalizedAbsoluteValue F s) ^
      (finrank F A - lieAlgebraRank F A)) * wη a := by
  simp only [adjointEtaWeight, absE_toReal_eq_residueNormalizedAbsoluteValue,
    adjointEta_smul, map_mul, map_pow]
  exact Real.sqrt_mul (pow_nonneg ((LocalField.residueNormalizedAbsoluteValue F).nonneg s) _) _

variable (x : A) [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
  [BorelSpace (LeftQuotient (conjugationCentralizer x))]
  (ν : Measure (LeftQuotient (conjugationCentralizer x))) (hconv : OrbitalIntegralConverges x ν)

/-- For a noncommutative semisimple algebra, the local essential bounds off the
central nilpotent translates for all regular orbital Fourier densities imply the
compact weighted density bound for a regular orbit. -/
def OrbitalFourierBoundFromAnnuliStatement (ψ : UnitaryAdditiveCharacter F)
    (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B) (μ : AdditiveHaarMeasure A)
    (μG : Measure Aˣ) (μH : Measure (conjugationCentralizer x)) [μH.IsMulRightInvariant]
    (θ : A → ℂ) : Prop :=
  have := ‹IsSemisimpleRing A›
  have := ‹CharZero F›
  have := ‹BorelSpace Aˣ›
  have := ‹BorelSpace (LeftQuotient (conjugationCentralizer x))›
  (∃ a b : A, a * b ≠ b * a) → x ∈ regularSet F A → μG.IsHaarMeasure → μH.IsHaarMeasure →
  IsCompatible (conjugationCentralizer x) μG μH ν → LocallyIntegrable θ μ.measure →
  (∀ f : SchwartzBruhat A, distributionFourier ψ hB.isSymm hB.nondegenerate μ
    (orbitalDistribution x ν hconv) f = ∫ y, θ y * f y ∂μ.measure) →
  (∀ R ∈ regularOrbitals F (univ : Set A), ∀ ϑ : A → ℂ, LocallyIntegrable ϑ μ.measure →
    (∀ f : SchwartzBruhat A, distributionFourier ψ hB.isSymm hB.nondegenerate μ R f =
      ∫ y, ϑ y * f y ∂μ.measure) → LocalWeightedBoundsAwayFromCentralNilpotents F μ.measure ϑ) →
  HasWeightedDensity μ.measure wη (distributionFourier ψ hB.isSymm hB.nondegenerate μ
    (orbitalDistribution x ν hconv))

set_option maxHeartbeats 2700000 in
theorem orbitalFourierBoundFromAnnuli (ψ : UnitaryAdditiveCharacter F)
    (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B) (μ : AdditiveHaarMeasure A)
    (μG : Measure Aˣ) (μH : Measure (conjugationCentralizer x)) [μH.IsMulRightInvariant]
    (θ : A → ℂ) : OrbitalFourierBoundFromAnnuliStatement F x ν hconv ψ B hB μ μG μH θ := by
  classical
  intro hNoncomm hx _ _ hν hθ hθTest hOff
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
  have hCov := orbitalFourierWeightCovariance x ν hconv ψ B hB μ μG μH θ hν hθ hθTest
  let O := orbitalDistribution x ν hconv
  let H := distributionFourier ψ hB.isSymm hB.nondegenerate μ
  let β := μ.measure
  have hxw : 0 < wη x := Real.sqrt_pos.mpr (ENNReal.toReal_pos (absE_ne_zero hx) (absE_ne_top _))
  let S := Metric.closedBall (0 : F) 1
  let I := {s : Fˣ // (s : F) ∈ S}
  let χ (s : Fˣ) (y : A) := θ (s • y)
  have hχ (s : Fˣ) : LocallyIntegrable (χ s) β := locallyIntegrable_smulArgument μ s hθ
  have hχT (s : Fˣ) (f : SchwartzBruhat A) : H (dilateDistribution s O) f = ∫ y, χ s y * f y ∂β :=
    fourierDilationDensity ψ hB.isSymm hB.nondegenerate μ s O θ hθTest f
  let N (s : I) := normalizedDilatedOrbital x ν hconv s.val
  let a (s : I) := wη ((s.val : F) • x)
  let ρ (s : I) (y : A) : ℂ := a s • χ s.val y
  have hρ (s : I) : LocallyIntegrable (ρ s) β := (hχ s.val).smul (a s)
  have hρT (s : I) (f : SchwartzBruhat A) : H (N s) f = ∫ y, ρ s y * f y ∂β := by
    change H (a s • dilateDistribution s.val O) f = _
    rw [LinearMap.map_smul_of_tower, LinearMap.smul_apply, hχT, ← integral_smul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => (smul_mul_assoc (a s) (χ s.val y) (f y)).symm
  have hχOff (s : I) : LocalWeightedBoundsAwayFromCentralNilpotents F β (χ s.val) := by
    have hmem := dilateDistribution_mem_regularOrbitals x ν hconv hx s.val μG μH hν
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
    obtain ⟨P,hP,hPoff,hCover⟩ := cartanAnnulusCover F π K hp hK hNoncomm
    obtain ⟨L,hL,hLo,hPL⟩ := CompactOpenExhaustion.exists_superset P hP
    let U : Set A := L
    have hU : IsCompact U := hL
    have hUo : IsOpen U := hLo
    have hPU : P ⊆ U := hPL
    obtain ⟨n,j,b,M,hM,hb,hExpansion⟩ :=
      exists_scaled_orbital_fourier_expansion x ν hconv μG μH ψ B hB.isSymm hB.nondegenerate
        μ S U hx inferInstance inferInstance hν (isCompact_closedBall _ _) hU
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
    let J := I × (Subalgebra.center F A × Aˣ)
    let E (i : J) := conjugationHomeomorph i.2.2 ''
      (Homeomorph.addRight (i.2.1 : A) '' (scale i.1 '' W))
    have hEo (i : J) : IsOpen (E i) := (conjugationHomeomorph i.2.2).isOpenMap _
      ((Homeomorph.addRight (i.2.1 : A)).isOpenMap _ ((scale i.1).isOpenMap _ hWo))
    have hEC (i : J) : ∀ᵐ y ∂β.restrict (E i), w y ≤ C := by
      let T := Homeomorph.addRight (i.2.1 : A)
      let G := conjugationHomeomorph i.2.2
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
      filter_upwards [hBndT,ae_restrict_of_ae (hCov.1 i.2.2)] with y hy hy'
      exact hy'.le.trans hy
    have hKsub : K ∩ regularSet F A ⊆ ⋃ i, E i := by
      intro y hy
      obtain ⟨s,hs,v,hv,z,hz,g,rfl⟩ := hCover y hy.1 hy.2
      let s₀ : I := ⟨s,Metric.mem_closedBall.mpr (by simpa using hs)⟩
      let i : J := (s₀,⟨z,hz⟩,g)
      apply mem_iUnion.mpr
      exact ⟨i,⟨_,⟨_,⟨v,hPW hv,rfl⟩,rfl⟩,rfl⟩⟩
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
