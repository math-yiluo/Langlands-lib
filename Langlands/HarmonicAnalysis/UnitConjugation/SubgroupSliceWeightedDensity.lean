import Langlands.HarmonicAnalysis.Distribution.VolumeDensityComparison
import Langlands.HarmonicAnalysis.UnitConjugation.FourierBoundReduction
import Langlands.HarmonicAnalysis.UnitConjugation.LieSliceVolumeDescent
import Langlands.HarmonicAnalysis.UnitConjugation.SliceDiscriminantFactor
import Langlands.HarmonicAnalysis.UnitConjugation.RegularSetConull
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCartanNeighborhood

/-! # Local weighted estimates from subgroup slice descent -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function MeasureTheory Set _root_.Topology FourierBoundReduction
open LinearHaarScaling.Internal (absE)

universe u v

section Tensor

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (ν : Measure Y) [IsFiniteMeasureOnCompacts ν]

omit [T2Space X] [BorelSpace X] [T2Space Y] [BorelSpace Y] in
private theorem locallyIntegrable_prod_snd {θ : Y → ℂ} (hθ : LocallyIntegrable θ ν) :
    LocallyIntegrable (θ ∘ Prod.snd) (μ.prod ν) := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  let C := Prod.fst '' K
  let D := Prod.snd '' K
  have hC : IsCompact C := hK.image continuous_fst
  have hD : IsCompact D := hK.image continuous_snd
  have : IsFiniteMeasure (μ.restrict C) := isFiniteMeasure_restrict.2 hC.measure_ne_top
  have h : IntegrableOn (θ ∘ Prod.snd) (C ×ˢ D) (μ.prod ν) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact (hθ.integrableOn_isCompact hD).comp_snd (μ.restrict C)
  exact h.mono_set fun z hz => ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩

private theorem tensor_eq_integral {θ : Y → ℂ} (hθ : LocallyIntegrable θ ν)
    (T : Distribution Y) (hT : ∀ f : SchwartzBruhat Y, T f = ∫ y, θ y * f y ∂ν)
    (f : SchwartzBruhat (X × Y)) :
    Distribution.tensor (Distribution.ofMeasure μ) T f =
      ∫ z, θ z.2 * f z ∂(μ.prod ν) := by
  have hF := (locallyIntegrable_prod_snd μ ν hθ).integrable_smul_right_of_hasCompactSupport
    f.continuous f.hasCompactSupport
  rw [Distribution.tensor_apply, Distribution.ofMeasure_apply,
    integral_prod _ (show Integrable (fun z => θ z.2 * f z) _ from hF)]
  apply integral_congr_ae
  filter_upwards with x
  rw [Distribution.partialApplySnd_apply, hT]
  rfl

end Tensor

variable {F : Type u} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
  {A : Type v} [NormedRing A] [NormedAlgebra F A] [IsModuleTopology F A] [FiniteDimensional F A]
  [TotallyDisconnectedSpace A] [SecondCountableTopology A] [LocallyCompactSpace A]
  [MeasurableSpace A] [BorelSpace A]
  [TotallyDisconnectedSpace Aˣ] [SecondCountableTopology Aˣ]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ] (S : A)

local notation "B" => (Subalgebra.centralizer F (Set.singleton S))
local notation "W" => LinearMap.range (adjointEndomorphism F S)
local notation "wη" => adjointEtaWeight F

variable [IsModuleTopology F (Subalgebra.centralizer F (Set.singleton S))]
  [MeasurableSpace (Subalgebra.centralizer F (Set.singleton S))]
  [BorelSpace (Subalgebra.centralizer F (Set.singleton S))]

variable (Γ : Subgroup Aˣ) [LocallyCompactSpace Γ]


/-- Local discriminant-weighted essential bounds ascend from a transverse centralizer
slice when the ambient distribution has a locally integrable density. -/
def SubgroupSliceWeightedDensity (U : Set B)
    (μ : Measure A) (μG : Measure Γ) [IsFiniteMeasureOnCompacts μG]
    (ν : Measure B) (θ : A → ℂ) : Prop :=
  have := ‹BorelSpace (Subalgebra.centralizer F (Set.singleton S))›;
  have := ‹IsModuleTopology F (Subalgebra.centralizer F (Set.singleton S))›;
  have := ‹BorelSpace Aˣ›;
  have := ‹SecondCountableTopology Aˣ›;
  have := ‹TotallyDisconnectedSpace Aˣ›;
  have := ‹LocallyCompactSpace Γ›;
  have := ‹LocallyCompactSpace A›;
  have := ‹SecondCountableTopology A›;
  have := ‹TotallyDisconnectedSpace A›;
  have := ‹IsModuleTopology F A›;
  ∀ hU : IsClopen U, IsOpen (conjugationSaturation (Subtype.val '' U : Set A)) →
  IsCompl (B).toSubmodule W →
  (∀ y ∈ U, Injective (sliceIntertwiner y y)) →
  ∀ (P : SchwartzBruhat (Γ × U) →ₗ[ℂ] SchwartzBruhat A),
  SchwartzBruhat.IsTestPushforward (μG.prod (ν.comap Subtype.val)) μ
    ((fun t : Γ × U => conjugationHomeomorph t.1.val t.2.val.val)) P →
  ∀ (D : Distribution A) (T : Distribution U),
  D.comp P = Distribution.tensor (Distribution.ofMeasure μG) T →
  (∀ f : SchwartzBruhat A, D f = ∫ y, θ y * f y ∂μ) →
  HasWeightedDensity ν wη (T.comp (SchwartzBruhat.restrictClosed hU.isClosed)) →
  ∀ z : Γ × U, ∃ V : Set A, IsOpen V ∧ (fun t : Γ × U => conjugationHomeomorph t.1.val t.2.val.val) z ∈ V ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ y ∂μ.restrict V, ‖θ y‖ * wη y ≤ C

set_option maxHeartbeats 600000 in
theorem subgroupSliceWeightedDensity (U : Set B)
    (μ : Measure A) [μ.IsAddHaarMeasure] (μG : Measure Γ) [μG.IsHaarMeasure]
    (ν : Measure B) [ν.IsAddHaarMeasure] (θ : A → ℂ)
    (hθm : Measurable θ) (hθ : LocallyIntegrable θ μ) :
    SubgroupSliceWeightedDensity S Γ U μ μG ν θ := by
  intro hU hΩ hS hInj P hP D T hT hD hB z
  let ξ := ν.comap (Subtype.val : U → B)
  let ρ := μG.prod ξ
  have : SecondCountableTopology Γ := IsEmbedding.subtypeVal.secondCountableTopology
  let p := (fun t : Γ × U => conjugationHomeomorph t.1.val t.2.val.val)
  have hp : Continuous p :=
    ((Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd)).mul
      (Units.continuous_coe_inv.comp (continuous_subtype_val.comp continuous_fst))
  have hχ := hU.isOpen.isOpenEmbedding_subtypeVal
  have : SecondCountableTopology B := IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology U := IsEmbedding.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace B := locallyCompactSpace_of_finiteDimensional F B
  have : LocallyCompactSpace U := hU.isOpen.locallyCompactSpace
  have : TotallyDisconnectedSpace U := inferInstance
  have : IsFiniteMeasureOnCompacts ξ :=
    IsFiniteMeasureOnCompacts.comap' ν continuous_subtype_val hχ.measurableEmbedding
  have : ξ.IsOpenPosMeasure := Measure.IsOpenPosMeasure.comap ν hχ
  obtain ⟨θB, hθB, hDens, hBound⟩ := hB
  let r (y : U) := θB y.val
  have hr : LocallyIntegrable r ξ :=
    (locallyIntegrable_comap hU.isOpen.measurableSet).2 (hθB.locallyIntegrableOn U)
  have hTr (b : SchwartzBruhat U) : T b = ∫ y, r y * b y ∂ξ := by
    let b' := SchwartzBruhat.extendZero hU.isOpen b
    have hb' : SchwartzBruhat.restrictClosed hU.isClosed b' = b := by
      ext y
      exact SchwartzBruhat.extendZero_apply_subtype hU.isOpen b y
    have he := hDens b'
    change T (SchwartzBruhat.restrictClosed hU.isClosed b') = _ at he
    rw [hb'] at he
    rw [he, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      (f := fun y => θB y * b' y) (fun y hy => by
        rw [show b' y = 0 from SchwartzBruhat.extendZero_apply_of_not_mem hU.isOpen b hy, mul_zero])]
    calc
      _ = ∫ y : U, θB y.val * b' y.val ∂ξ :=
        (integral_subtype_comap (μ := ν) hU.isOpen.measurableSet (fun y => θB y * b' y)).symm
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun y =>
        congrArg (θB y.val * ·) (SchwartzBruhat.extendZero_apply_subtype hU.isOpen b y))
  have hDensityPull : θ ∘ p =ᵐ[ρ] r ∘ Prod.snd :=
    volumeDensityComparison ρ μ p P θ (r ∘ Prod.snd) hp hP hθ
      (locallyIntegrable_prod_snd μG ξ hr) (fun f => by
        rw [← hD]
        change (D.comp P) f = _
        rw [hT]
        exact tensor_eq_integral μG ξ hr T hTr f)
  obtain ⟨K, hKc, hK, hz, _⟩ := exists_compact_clopen (Filter.univ_mem : univ ∈ 𝓝 z)
  let L : Set B := (fun z : Γ × U => z.2.val) '' K
  have hL : IsCompact L := hKc.image (continuous_subtype_val.comp continuous_snd)
  obtain ⟨C, hC⟩ := hBound L hL
  let d (y : B) : ℝ := Real.sqrt (absE ((sliceIntertwiner y y).charpoly.coeff 0)).toReal
  obtain ⟨c, hc⟩ := hL.exists_bound_of_continuousOn (continuous_sliceDiscriminantWeight F S).continuousOn
  have hRegB : ∀ᵐ y : U ∂ξ, y.val ∈ regularSet F B :=
    (ae_restrict_iff_subtype hU.isOpen.measurableSet).mp
      (ae_restrict_of_ae (regularSetConull F B ν))
  have hReg := (Measure.quasiMeasurePreserving_snd (μ := μG) (ν := ξ)).ae hRegB
  have hEqReg := sliceRegularSet F A S hS U ⟨z.2.val, z.2.property⟩ hU.isOpen hΩ hInj
  have hLocal : ∀ᵐ t ∂ρ.restrict K, ‖θ (p t)‖ * wη (p t) ≤ max C 0 * max c 0 := by
    filter_upwards [ae_restrict_of_ae hDensityPull, ae_restrict_of_ae hReg,
      ae_restrict_mem hK.isOpen.measurableSet] with t ht htReg htK
    have htL : t.2.val ∈ L := mem_image_of_mem _ htK
    have hFactor : wη (p t) = wη t.2.val * d t.2.val := by
      have h := adjointEtaWeight_slice F hS t.2.val (hInj t.2.val t.2.property)
        ((hEqReg _ t.2.property).mpr htReg) htReg
      change wη (conjugationHomeomorph t.1.val t.2.val.val) = _
      unfold adjointEtaWeight at h ⊢
      rwa [conjugationHomeomorph_apply, adjointEta_conj]
    change θ (p t) = θB t.2.val at ht
    rw [ht, hFactor, ← mul_assoc]
    exact mul_le_mul ((hC t.2.val htL).trans (le_max_left _ _))
      ((le_abs_self _).trans ((hc _ htL).trans (le_max_left _ _)))
      (Real.sqrt_nonneg _) (le_max_right _ _)
  have hw : Continuous (wη : A → ℝ) := by
    change Continuous (fun y : A => Real.sqrt (absE (adjointEta F y)).toReal)
    simp_rw [absE_toReal_eq_residueNormalizedAbsoluteValue]
    exact Real.continuous_sqrt.comp ((Plancherel.continuous_residueNormalizedAbsoluteValue F).comp
      (continuous_adjointEta F A))
  have hm : MeasurableSet {y | ‖θ y‖ * wη y ≤ max C 0 * max c 0} :=
    measurableSet_le (hθm.norm.mul hw.measurable) measurable_const
  obtain ⟨V, hV, hzV, hVbound⟩ :=
    exists_open_ae_of_testPushforward ρ μ p P hp hP hKc hK hz hm hLocal
  refine ⟨V, hV, hzV, _, mul_nonneg (le_max_right _ _) (le_max_right _ _), hVbound⟩

end Langlands.HarmonicAnalysis.UnitConjugation
