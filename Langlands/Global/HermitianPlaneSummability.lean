import Langlands.Global.HermitianPlaneDecay
import Langlands.Global.HermitianPlaneHaar
import Langlands.Global.HermitianMiddleProjection

/-! # Absolute summability of the extended Hermitian phase integrals -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
    {d : ℕ} (e : Basis (Fin d) ℚ ((ι → D) × D × D))
local notation "A" => ℝ ⊗[ℚ] D
local notation "Af" => FiniteAdeles ℚ
local notation "F" => Af ⊗[ℚ] D
local notation "Z" => adelicPlaneSpace ι D
open Set
open scoped Classical ENNReal Pointwise
local notation "X" => planeSpaceOver ι D ℝ
local notation "Xf" => planeSpaceOver ι D Af
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : T2Space F := (planeCoefficientCoordinates (D := D) Af).symm.t2Space
private local instance : SecondCountableTopology F :=
  (planeCoefficientCoordinates (D := D) Af).secondCountableTopology
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
private local instance : LocallyCompactSpace F :=
  (planeCoefficientCoordinates (D := D) Af).isClosedEmbedding.locallyCompactSpace
open Langlands.Automorphic.CuspidalWhittaker
open scoped ComplexConjugate
private local instance : MeasurableAdd Z :=
  ⟨fun _ => (continuous_const.add continuous_id).measurable,
    fun _ => (continuous_id.add continuous_const).measurable⟩
private local instance : MeasurableNeg Z := ⟨continuous_neg.measurable⟩

theorem exists_planeDisplacements_of_compact {S : Set Xf} (hS : IsCompact S) :
    ∃ U : AddSubgroup F, IsCompact (U : Set F) ∧ S ⊆ planeDisplacements U ι := by
  let D₀ := ⋃ i : ι, (fun x : Xf => x.1 i) '' S
  have hD : IsCompact D₀ := isCompact_iUnion fun i =>
    hS.image ((continuous_apply i).comp continuous_fst)
  obtain ⟨U,hU,_,hs⟩ := exists_compact_open_frame_subgroup
    (hD.union ((hS.image continuous_snd.fst).union (hS.image continuous_snd.snd)))
  exact ⟨U,hU,fun x hx => ⟨fun i => hs (.inl (mem_iUnion.mpr ⟨i,x,hx,rfl⟩)),
    hs (.inr (.inl ⟨x,hx,rfl⟩)),hs (.inr (.inr ⟨x,hx,rfl⟩))⟩⟩

/-- A denominator bound in row coordinates gives compact support in the finite factor. -/
theorem exists_plane_finite_support (f : Z → ℂ) (hf : IsRowDominated ℚ d (planeRowTest e f)) :
    ∃ S : Set Xf, IsCompact S ∧ ∀ x : Z, f x ≠ 0 → x.2 ∈ S := by
  obtain ⟨a,ha,hs,_⟩ := hf
  have ha' : algebraMap (𝓞 ℚ) ℚ a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 ℚ) ℚ)).mpr ha
  have hu : IsUnit (algebraMap (𝓞 ℚ) Af a) := by
    rw [IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ Af]
    exact (isUnit_iff_ne_zero.mpr ha').map (algebraMap ℚ Af)
  obtain ⟨u,hu⟩ := hu
  let L := univ.pi fun _ : Fin d => (integralFiniteAdeles ℚ : Set Af)
  have hL : IsCompact L := isCompact_univ_pi fun _ => isCompact_integralFiniteAdeles ℚ
  let g := fun z : FinRow ℚ d => (finitePlaneRow e).symm (fun i => (↑u⁻¹ : Af) * z i)
  have hg : Continuous g := (finitePlaneRow e).symm.continuous.comp
    (continuous_pi fun i => continuous_const.mul (continuous_apply i))
  refine ⟨g '' L,hL.image hg,fun x hx => ?_⟩
  have hn : planeRowTest e f (planeRow e x) ≠ 0 := by simpa [planeRowTest] using hx
  refine ⟨fun i => (u : Af) * finitePlaneRow e x.2 i,fun i _ => ?_,?_⟩
  · rw [hu,← planeRow_finite e x]
    exact hs _ hn i
  · simp [g,← mul_assoc]

/-- Rapid decay transported from the row norm to the original real norm. -/
theorem exists_plane_real_bound (f : Z → ℂ) (hf : IsRowDominated ℚ d (planeRowTest e f)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Z, ‖f x‖ * max 1 ‖x.1‖ ^ m ≤ C := by
  obtain ⟨_,_,_,hd⟩ := hf
  obtain ⟨M,hM⟩ := hd m
  let L := (archPlaneRow e).symm.toContinuousLinearMap
  let B := 1 + ‖L‖
  have hb : 1 ≤ B := le_add_of_nonneg_right L.opNorm_nonneg
  have hb' : 0 ≤ B := zero_le_one.trans hb
  refine ⟨B ^ m * max 0 M,by positivity,fun x => ?_⟩
  let y := archPlaneRow e x.1
  have hx : max 1 ‖x.1‖ ≤ B * (1 + ‖y‖) := by
    refine max_le (one_le_mul_of_one_le_of_one_le hb (le_add_of_nonneg_right (norm_nonneg _))) ?_
    have hy : L y = x.1 := (archPlaneRow e).symm_apply_apply _
    exact (congrArg norm hy.symm).le.trans ((L.le_opNorm y).trans
      (mul_le_mul (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_left zero_le_one)
        (norm_nonneg _) hb'))
  have h : (1 + ‖y‖) ^ m * ‖f x‖ ≤ M := by
    simpa only [planeRow_arch,planeRowTest,Function.comp_apply,ContinuousAddEquiv.symm_apply_apply,y]
      using hM (planeRow e x)
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx m) (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_max_of_le_right h) (by positivity)

variable (μ : Measure (adelicPlaneSpace ι D)) [μ.IsAddHaarMeasure]

theorem exists_plane_overlap (f : Z → ℂ) (hf : IsRowDominated ℚ d (planeRowTest e f))
    (hi : Integrable f μ) (m : ℕ) : ∃ U : AddSubgroup F, IsCompact (U : Set F) ∧
      ∃ C : ℝ, 0 ≤ C ∧ HasOverlapBound μ (planeDisplacements U ι) m C f := by
  obtain ⟨S,hS,hs⟩ := exists_plane_finite_support e f hf
  obtain ⟨U,hU,hsub⟩ := exists_planeDisplacements_of_compact hS
  obtain ⟨C,hC,hb⟩ := exists_plane_real_bound e f hf m
  refine ⟨U,hU,2 * (∫ x, ‖f x‖ ∂μ) * (2 ^ m * C),?_,?_⟩
  · have : 0 ≤ ∫ x, ‖f x‖ ∂μ := integral_nonneg fun x => norm_nonneg _
    positivity
  apply hasOverlapBound_of_decay μ _ f hi m (0 : X)
  · exact fun x hx => Classical.byContradiction fun h => hx (hsub (hs x h))
  · simpa only [sub_zero] using hb

omit [μ.IsAddHaarMeasure] in
private theorem plane_overlap_mono {U V : AddSubgroup F} {C C' : ℝ} {m : ℕ} {f : Z → ℂ}
    (h : HasOverlapBound μ (planeDisplacements U ι) m C f) (hu : U ≤ V) (hc : C ≤ C') :
    HasOverlapBound μ (planeDisplacements V ι) m C' f := by
  exact ⟨fun z hz => h.1 z fun hx => hz ⟨fun i => hu (hx.1 i),hu hx.2.1,hu hx.2.2⟩,
    fun z => (h.2 z).trans hc⟩

variable [IsSimpleRing D] (θ : AlgebraInvolution ℚ D) (c : ι → D)
    (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))
local notation "P" => adelicPlanePairing θ c
local notation "μ₀" => planeHaar e
local notation "T" => phaseFourier μ₀ P
local notation "Q" => adelicPlanePhase θ c

include hc hu in
/-- Termwise Fourier identity under negative inversion of the frequency. -/
theorem planePhaseIntegral_fourier (f : Z → ℂ) (hf : planeRowTest e f ∈ schwartzBruhat ℚ d)
    (t : symmetricFrequency θ) :
    planePhaseIntegral e θ c (T f) (frequencyInversion θ t) = planePhaseIntegral e θ c f t := by
  have : (μ₀).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ₀
  have : (μ₀).IsNegInvariant := IsAddHaarMeasure.isNegInvariant_of_regular μ₀
  have hi := isPlaneRowTest_of_schwartzBruhat e f hf
  obtain ⟨hF,hs⟩ := planeFourier_properties e θ c hc hu f hf
  obtain ⟨E,hE⟩ := adelicPlaneRight_permutes (ι := ι) t.val
  exact integral_phaseFourier_inversePhase μ₀ P (planeVectorLattice ι D)
    (adelicPlanePairing_add_right θ c) (adelicPlanePairing_add_left θ c)
    (isAddFundamentalDomain_planeDomain e) f hi.2.1 hF (hasPhasePoisson_plane e θ c hc hu f hi hs)
    (Q t) (Q (frequencyInversion θ t)) (continuousPlaneRight t.val).toHomeomorph.toMeasurableEquiv
    (measurePreserving_continuousPlaneRight e t.val) (map_add (adelicPlaneRight (ι := ι) t.val)) E hE
    (continuous_subtype_val.comp (continuous_adelicPlanePhase θ c t)).measurable
    (adelicPlanePhase_lattice θ c t) (adelicPlanePhase_add θ c t) (adelicPlanePhase_inversion θ c t)

include hc hu in
/-- The phase coefficients of a row Schwartz–Bruhat test and its Fourier
transform are absolutely summable for a nonempty diagonal block. -/
theorem summable_planePhaseIntegral [Nonempty ι] (hθ : θ.IsSecondKind)
    (hdiv : ∀ u : D, u ≠ 0 → IsUnit u) (f : Z → ℂ) (hf : planeRowTest e f ∈ schwartzBruhat ℚ d) :
    Summable (planePhaseIntegral e θ c f) ∧ Summable (planePhaseIntegral e θ c (T f)) := by
  have hi := isPlaneRowTest_of_schwartzBruhat e f hf
  have hf' := planeFourier_isPlaneRowTest e θ c hc hu f hf
  obtain ⟨U,hU,C,hC,ho⟩ := exists_plane_overlap e μ₀ f hi.2.2 hi.2.1 (finrank ℝ X + 1)
  obtain ⟨V,hV,C',_,ho'⟩ := exists_plane_overlap (planeDualBasis e θ c hc hu) μ₀ _ hf'.2.2
    (planeFourier_properties e θ c hc hu f hf).1 (finrank ℝ X + 1)
  have huv : IsCompact ((U ⊔ V : AddSubgroup F) : Set F) := by
    have he : ((U ⊔ V : AddSubgroup F) : Set F) = (U : Set F) + (V : Set F) := by
      ext x
      exact AddSubgroup.mem_sup
    rw [he]
    exact hU.add hV
  have hs := summable_planePhaseIntegral_of_overlap e θ c _ hc hu hθ hdiv huv
    (le_max_of_le_left hC) f hf (plane_overlap_mono μ₀ ho le_sup_left (le_max_left C C'))
    (plane_overlap_mono μ₀ ho' le_sup_right (le_max_right C C'))
  exact ⟨hs,(frequencyInversion θ).summable_iff.mp
    (hs.congr fun t => (planePhaseIntegral_fourier e θ c hc hu f hf t).symm)⟩

end Langlands.Global.WeilSiegel
