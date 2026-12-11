import Langlands.Representation.Archimedean.ModularIwasawaAveraging
import Langlands.Representation.RealReductive.InducedCompactPictureHilbertSchmidt
import Langlands.Representation.RealReductive.InducedCompactPictureLeviAction
import Langlands.Representation.RealReductive.InductionSmoothing

/-! # Extension by zero of the integrated Levi kernel -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Set Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported InnerProductSpace NNReal

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Langlands.RealReductive.ParabolicPair

universe u v w

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : ParabolicPair R)
  (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

private theorem adjoint_inducing_action (hδ : δ.IsUnitary) (m : P.zeroLeviSubgroup) :
    (δ.action m).adjoint = δ.action m⁻¹ := by
  ext1 a
  apply ext_inner_right ℂ
  intro b
  rw [ContinuousLinearMap.adjoint_inner_left]
  have h := hδ m (δ.action m⁻¹ a) b
  rwa [P.action_action_inv δ m a] at h

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  [MeasurableSpace P.zeroLeviSubgroup] [BorelSpace P.zeroLeviSubgroup]
  [MeasurableSpace P.zeroLevi.zeroGroup] [BorelSpace P.zeroLevi.zeroGroup]
  [MeasurableSpace P.splitPartSlice] [BorelSpace P.splitPartSlice]
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
  (μM : Measure P.zeroLevi.zeroGroup) (μA : Measure P.splitPartSlice)
  (μN : Measure P.nilradicalSubgroup)

local notation "K" => R.maximalCompact
local notation "eK" => R.maximalCompactZeroGroupEquiv
local notation "dk" => R.maximalCompactHaar
local notation "μL" => P.leviSliceProductMeasure μM μA
local notation "B[" f "]" => P.inducedLeviKernel μM μA μN δ ν f
local notation "T[" f "]" => P.inducedLeviKernelOperator δ ν μM μA μN f
local notation "S" => P.normalizedInductionSpace δ ν

section Kernel

variable [IsFiniteMeasureOnCompacts μM] [IsFiniteMeasureOnCompacts μA]
  [IsFiniteMeasureOnCompacts μN]

omit [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  [MeasurableSpace P.zeroLeviSubgroup] [BorelSpace P.zeroLeviSubgroup] in
theorem inducedLeviKernelOperator_ae_apply
    (f : C_c(R.zeroGroup, ℂ)) (v : Lp δ.Space 2 dk) :
    (T[f] v : K → δ.Space) =ᵐ[dk] fun k => ∫ y, B[f] (k, y) (v y) ∂dk := by
  let := R.secondCountableTopology
  let : SecondCountableTopology K :=
    TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  exact continuousOperatorKernel_ae_apply dk (B[f]) v

/-- The pointwise adjoint of a Levi kernel row applied to a fixed vector. -/
def inducedLeviKernelAdjointRow (f : C_c(R.zeroGroup, ℂ)) (k : K) (a : δ.Space) :
    C(K, δ.Space) :=
  ⟨fun y => (B[f] (k, y)).adjoint a,
    (ContinuousLinearMap.adjoint.continuous.comp
      ((B[f]).continuous.comp (continuous_const.prodMk continuous_id))).clm_apply continuous_const⟩

end Kernel

variable [IsHaarMeasure μM] [IsHaarMeasure μA] [IsHaarMeasure μN]

private def inducingSliceInclusion : P.inducingSlice →* P.inducingSubgroup where
  toFun s := ⟨(s : R.zeroGroup), s.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Under right translation by an element of the compact Levi, a kernel
row is composed with the corresponding inducing operator. -/
theorem inducedLeviKernel_mul_right
    (f : C_c(R.zeroGroup, ℂ)) (k k' m : K) (hm : (m : G) ∈ P.zeroLeviSubgroup) :
    B[f] (k, k' * m) = (B[f] (k, k')).comp (δ.action ⟨m, hm⟩) := by
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  let : LocallyCompactSpace P.inducingSlice := P.isClosed_inducingSlice.locallyCompactSpace
  let : SecondCountableTopology P.inducingSlice :=
    TopologicalSpace.Subtype.secondCountableTopology (P.inducingSlice : Set R.zeroGroup)
  let : SecondCountableTopology P.leviSlice :=
    TopologicalSpace.Subtype.secondCountableTopology (P.leviSlice : Set R.zeroGroup)
  let p : P.inducingSlice := ⟨eK m, P.leviSubgroup_le_inducingSubgroup hm.1⟩
  let μP := P.inducingSliceHaar μL μN
  let : IsHaarMeasure μL := P.isHaarMeasure_leviSliceProductMeasure μM μA
  let : IsHaarMeasure μP := P.isHaarMeasure_inducingSliceHaar μL μN
  have hK : IsCompact (R.maximalCompact.subgroupOf R.zeroGroup : Set R.zeroGroup) :=
    R.isClosed_zeroGroup.isClosedEmbedding_subtypeVal.isCompact_preimage R.isCompact_maximalCompact
  have hp : (p : R.zeroGroup) ∈ R.maximalCompact.subgroupOf R.zeroGroup := (eK m).property
  have hmod := Langlands.Archimedean.modularCharacter_eq_one_of_mem_compact_intersection
    P.isClosed_inducingSlice hK p hp
  let r := (Homeomorph.mulRight p).toMeasurableEquiv
  have hright : MeasurePreserving r μP μP := by
    refine ⟨r.measurable, ?_⟩
    change μP.map (· * p) = μP
    rw [map_right_mul_eq_modularCharacterFun_smul]
    change modularCharacter p • μP = μP
    rw [hmod, one_smul]
  let e := P.inducingSliceHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e ((μL).prod μN) μP := ⟨e.measurable, rfl⟩
  let q := P.inducingSliceInclusion
  let F (z : K) (s : P.inducingSlice) (a : δ.Space) :=
    f ((eK k : R.zeroGroup) * (s : R.zeroGroup) * (eK z : R.zeroGroup)⁻¹) •
      P.inducingRep δ ν (q s) a
  have hB (z : K) (a : δ.Space) : B[f] (k, z) a = ∫ s, F z s a ∂μP := by
    rw [← he.integral_comp']
    exact (P.integral_inducingSliceVector_eq_inducedLeviKernel δ ν μM μA μN f k z a).symm
  have hδ : P.inducingRep δ ν (q p) = δ.action ⟨m, hm⟩ :=
    P.inducingRep_of_mem δ ν (m := q p) hm
  ext1 a
  change B[f] (k, k' * m) a = B[f] (k, k') (δ.action ⟨m, hm⟩ a)
  rw [hB, hB, ← hright.integral_comp']
  apply integral_congr_ae
  filter_upwards with s
  have hmul : (eK (k' * m) : R.zeroGroup) = (eK k' : R.zeroGroup) * (eK m : R.zeroGroup) :=
    congrArg Subtype.val (map_mul eK k' m)
  have harg :
      (eK k : R.zeroGroup) * ((s * p : P.inducingSlice) : R.zeroGroup) *
        (eK (k' * m) : R.zeroGroup)⁻¹ =
      (eK k : R.zeroGroup) * (s : R.zeroGroup) * (eK k' : R.zeroGroup)⁻¹ := by
    rw [Subgroup.coe_mul, hmul]
    change (eK k : R.zeroGroup) * ((s : R.zeroGroup) * (eK m : R.zeroGroup)) *
      ((eK k' : R.zeroGroup) * (eK m : R.zeroGroup))⁻¹ = _
    group
  change f ((eK k : R.zeroGroup) * ((s * p : P.inducingSlice) : R.zeroGroup) *
      (eK (k' * m) : R.zeroGroup)⁻¹) • P.inducingRep δ ν (q (s * p)) a =
    f ((eK k : R.zeroGroup) * (s : R.zeroGroup) * (eK k' : R.zeroGroup)⁻¹) •
      P.inducingRep δ ν (q s) (δ.action ⟨m, hm⟩ a)
  rw [harg, map_mul q, map_mul (P.inducingRep δ ν), hδ]
  rfl

theorem inducedLeviKernelAdjointRow_toLp_mem
    (hδ : δ.IsUnitary) (f : C_c(R.zeroGroup, ℂ)) (k : K) (a : δ.Space) :
    ContinuousMap.toLp 2 dk ℂ (P.inducedLeviKernelAdjointRow δ ν μM μA μN f k a) ∈ S := by
  apply P.toLp_mem_normalizedInductionSpace δ ν
  intro y m hk hm
  let m' : K := ⟨m, hk⟩
  change (B[f] (k, y * m')).adjoint a = δ.action ⟨m, hm⟩⁻¹ ((B[f] (k, y)).adjoint a)
  rw [P.inducedLeviKernel_mul_right δ ν μM μA μN f k y m' hm,
    ContinuousLinearMap.adjoint_comp, P.adjoint_inducing_action δ hδ]
  rfl

private theorem inducedLeviKernelOperator_eq_zero_of_mem_orthogonal
    (hδ : δ.IsUnitary) (f : C_c(R.zeroGroup, ℂ)) (v : Lp δ.Space 2 dk) (hv : v ∈ Sᗮ) :
    T[f] v = 0 := by
  apply Lp.ext
  filter_upwards [P.inducedLeviKernelOperator_ae_apply δ ν μM μA μN f v,
    Lp.coeFn_zero δ.Space 2 dk] with k hk hzero
  rw [hk, hzero]
  change (∫ y, B[f] (k, y) (v y) ∂dk) = 0
  apply ext_inner_left ℂ
  intro a
  rw [inner_zero_right]
  let row := P.inducedLeviKernelAdjointRow δ ν μM μA μN f k a
  let q := ContinuousMap.toLp 2 dk ℂ row
  have hq : q ∈ S := P.inducedLeviKernelAdjointRow_toLp_mem δ ν μM μA μN hδ f k a
  have horth := Submodule.inner_right_of_mem_orthogonal hq hv
  rw [L2.inner_def] at horth
  have hi := integrable_continuousKernel_apply dk (B[f]) v k
  change (innerSL ℂ a) (∫ y, B[f] (k, y) (v y) ∂dk) = 0
  rw [← (innerSL ℂ a).integral_comp_comm hi, ← horth]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := dk) (𝕜 := ℂ) row] with y hy
  change ⟪a, B[f] (k, y) (v y)⟫_ℂ = ⟪q y, v y⟫_ℂ
  rw [hy, ← ContinuousLinearMap.adjoint_inner_left (B[f] (k, y))]
  rfl

variable (μ : Measure R.zeroGroup) [IsHaarMeasure μ]

private theorem exists_pos_map_and_comp_inducedLeviKernelOperator :
    ∃ c : ℝ≥0, 0 < c ∧
      μ = c • Measure.map P.inducingSliceCompactMul (((μL).prod μN).prod dk) ∧
      ∀ f : C_c(R.zeroGroup, ℂ),
        (S).subtypeL.comp (P.compactSupportInductionAction δ ν μ f) =
          ((c : ℝ) : ℂ) • (T[f]).comp (S).subtypeL := by
  obtain ⟨c, hc, hμ, h⟩ := P.exists_pos_map_and_integral_inducedLeviKernel δ ν μM μA μN μ
  refine ⟨c, hc, hμ, fun f => ?_⟩
  apply ContinuousLinearMap.ext
  apply congrFun ((P.denseRange_normalizedInductionEmbed δ ν).equalizer
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) ?_)
  funext F
  change ((P.compactSupportInductionAction δ ν μ f (P.normalizedInductionEmbed δ ν F) : S) :
    Lp δ.Space 2 dk) = ((c : ℝ) : ℂ) • T[f] (P.normalizedInductionRestrict δ ν F)
  rw [P.compactSupportInductionAction_apply, ← P.toLp_integratedInductionCompactProfile δ ν μ f F]
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := dk) (𝕜 := ℂ)
      (P.integratedInductionCompactProfile δ ν μ f F),
    Lp.coeFn_smul ((c : ℝ) : ℂ) (T[f] (P.normalizedInductionRestrict δ ν F)),
    P.inducedLeviKernelOperator_ae_apply δ ν μM μA μN f (P.normalizedInductionRestrict δ ν F)]
    with k hprofile hsv hT
  rw [hprofile, hsv, Pi.smul_apply, hT, P.integratedInductionCompactProfile_apply, h f F k,
    RCLike.real_smul_eq_coe_smul («K» := ℂ)]
  congr 1
  apply integral_congr_ae
  filter_upwards [P.coeFn_normalizedInductionRestrict δ ν F] with k' hk'
  rw [hk']

/-- The Levi kernel operator is the integrated induction action extended
by zero, with the scalar of the forward Haar formula. -/
theorem exists_pos_map_and_inducedLeviKernelOperator_eq_extension (hδ : δ.IsUnitary) :
    ∃ c : ℝ≥0, 0 < c ∧
      μ = c • Measure.map P.inducingSliceCompactMul (((μL).prod μN).prod dk) ∧
      ∀ f : C_c(R.zeroGroup, ℂ),
        (S).subtypeL.comp ((P.compactSupportInductionAction δ ν μ f).comp
          (S).orthogonalProjectionOnto) = ((c : ℝ) : ℂ) • T[f] := by
  obtain ⟨c, hc, hμ, h⟩ := P.exists_pos_map_and_comp_inducedLeviKernelOperator δ ν μM μA μN μ
  refine ⟨c, hc, hμ, fun f => ?_⟩
  ext1 v
  have hv := DFunLike.congr_fun (h f) ((S).orthogonalProjectionOnto v)
  change (S).subtypeL (P.compactSupportInductionAction δ ν μ f ((S).orthogonalProjectionOnto v)) =
    ((c : ℝ) : ℂ) • T[f] ((S).starProjection v) at hv
  have hzero : T[f] (v - (S).starProjection v) = 0 :=
    P.inducedLeviKernelOperator_eq_zero_of_mem_orthogonal δ ν μM μA μN hδ f _
      ((S).sub_starProjection_mem_orthogonal v)
  rw [map_sub, sub_eq_zero] at hzero
  rw [← hzero] at hv
  exact hv

end Langlands.RealReductive.ParabolicPair
