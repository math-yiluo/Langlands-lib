import Langlands.HarmonicAnalysis.Distribution.RenardHeckeCompactHaar
import Langlands.Representation.RealReductive.InducedCompactPictureKernel
import Langlands.Representation.RealReductive.InductionRepresentation
import Langlands.Representation.RealReductive.ParabolicInducingSliceHaar

/-! # The induced slice action on smooth vectors in compact coordinates -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology
open scoped CompactlySupported NNReal

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

private def weightedCompactRestriction (f : C_c(R.zeroGroup, ℂ))
    (F : P.normalizedInductionSmooth δ ν) (g : R.zeroGroup) : C(R.maximalCompact, δ.Space) :=
  f g • P.normalizedInductionCompactRestriction δ ν (P.normalizedInductionTranslation δ ν g F)

private theorem integrable_weightedCompactRestriction (μ : Measure R.zeroGroup)
    [IsFiniteMeasureOnCompacts μ] (f : C_c(R.zeroGroup, ℂ))
    (F : P.normalizedInductionSmooth δ ν) :
    Integrable (P.weightedCompactRestriction δ ν f F) μ := by
  have h : Continuous (P.weightedCompactRestriction δ ν f F) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : R.zeroGroup × R.maximalCompact =>
      f p.1 • F.1 ((p.1 : G)⁻¹ * p.2))
    exact (f.continuous.comp continuous_fst).smul
      ((P.continuous_of_mem_normalizedInductionSmooth F.2).comp
        (((continuous_subtype_val.comp continuous_fst).inv).mul
          (continuous_subtype_val.comp continuous_snd)))
  exact h.integrable_of_hasCompactSupport f.hasCompactSupport.smul_right

/-- The continuous compact picture of the integrated smooth vector. -/
def integratedInductionCompactProfile (μ : Measure R.zeroGroup)
    (f : C_c(R.zeroGroup, ℂ)) (F : P.normalizedInductionSmooth δ ν) :
    C(R.maximalCompact, δ.Space) :=
  ∫ g, P.weightedCompactRestriction δ ν f F g ∂μ

theorem integratedInductionCompactProfile_apply (μ : Measure R.zeroGroup)
    [IsFiniteMeasureOnCompacts μ] (f : C_c(R.zeroGroup, ℂ))
    (F : P.normalizedInductionSmooth δ ν) (k : R.maximalCompact) :
    P.integratedInductionCompactProfile δ ν μ f F k =
      ∫ g : R.zeroGroup, f g • F.1 ((g : G)⁻¹ * k) ∂μ :=
  ContinuousMap.integral_apply (P.integrable_weightedCompactRestriction δ ν μ f F) k

/-- The Hilbert integrated action on the restriction of a smooth vector is the `L²` class of
its integrated compact profile. -/
theorem toLp_integratedInductionCompactProfile (μ : Measure R.zeroGroup)
    [IsFiniteMeasureOnCompacts μ] (f : C_c(R.zeroGroup, ℂ))
    (F : P.normalizedInductionSmooth δ ν) :
    ContinuousMap.toLp 2 R.maximalCompactHaar ℂ
        (P.integratedInductionCompactProfile δ ν μ f F) =
      ((∫ g : R.zeroGroup, f g • P.normalizedInductionRep δ ν (g : G)
        (P.normalizedInductionEmbed δ ν F) ∂μ : P.normalizedInductionSpace δ ν) :
          Lp δ.Space 2 R.maximalCompactHaar) := by
  let j := (P.normalizedInductionSpace δ ν).subtypeL
  let B := ContinuousMap.toLp (E := δ.Space) 2 R.maximalCompactHaar ℂ
  let W := P.weightedCompactRestriction δ ν f F
  let V (g : R.zeroGroup) := f g • P.normalizedInductionRep δ ν (g : G)
    (P.normalizedInductionEmbed δ ν F)
  have hV : Integrable V μ := by
    have hact := P.isContinuousRepresentation_normalizedInductionRep δ ν
    have hIn : Continuous (fun g : R.zeroGroup => ((g : G), P.normalizedInductionEmbed δ ν F)) :=
      continuous_subtype_val.prodMk continuous_const
    have h := hact.comp hIn
    exact (f.continuous.smul h).integrable_of_hasCompactSupport f.hasCompactSupport.smul_right
  change B (∫ g, W g ∂μ) = j (∫ g, V g ∂μ)
  rw [← B.integral_comp_comm (P.integrable_weightedCompactRestriction δ ν μ f F),
    ← j.integral_comp_comm hV]
  apply integral_congr_ae
  filter_upwards with g
  change B (f g • P.normalizedInductionCompactRestriction δ ν
    (P.normalizedInductionTranslation δ ν (g : G) F)) =
    j (f g • P.normalizedInductionRep δ ν (g : G) (P.normalizedInductionEmbed δ ν F))
  rw [map_smul, map_smul, P.normalizedInductionRep_embed]
  rfl

variable
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
  (μL : Measure P.leviSlice) (μN : Measure P.nilradicalSubgroup)

private theorem integrable_inducedKernel_section [FiniteDimensional ℂ δ.Space]
    [IsFiniteMeasureOnCompacts μL] [IsFiniteMeasureOnCompacts μN]
    (f : C_c(R.zeroGroup, ℂ)) (k k' : R.maximalCompact) :
    Integrable (fun x : P.leviSlice × P.nilradicalSubgroup =>
      f (R.maximalCompactZeroGroupEquiv k * (P.inducingSliceHomeomorph x : R.zeroGroup) *
        (R.maximalCompactZeroGroupEquiv k' : R.zeroGroup)⁻¹) •
          P.inducingRep δ ν (P.inducingSubgroupCoordinate x)) (μL.prod μN) := by
  let := R.secondCountableTopology_zeroGroup
  let := R.secondCountableTopology
  let : SecondCountableTopology P.nilradicalSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.nilradicalSubgroup : Set G)
  let e (k : R.maximalCompact) : R.zeroGroup := R.maximalCompactZeroGroupEquiv k
  let q (x : P.leviSlice × P.nilradicalSubgroup) : R.zeroGroup := P.inducingSliceHomeomorph x
  let t (x : P.leviSlice × P.nilradicalSubgroup) := e k * q x * (e k')⁻¹
  have hq : IsClosedEmbedding q :=
    P.isClosed_inducingSlice.isClosedEmbedding_subtypeVal.comp
      P.inducingSliceHomeomorph.isClosedEmbedding
  have ht : IsClosedEmbedding t :=
    (Homeomorph.mulRight (e k')⁻¹).isClosedEmbedding.comp
      ((Homeomorph.mulLeft (e k)).isClosedEmbedding.comp hq)
  have hδ : Continuous (fun x => P.inducingRep δ ν (P.inducingSubgroupCoordinate x)) := by
    apply continuous_clm_apply.mpr
    intro v
    have hact : Continuous (fun p : P.inducingSubgroup × δ.Space => P.inducingRep δ ν p.1 p.2) :=
      P.continuous_inducingRep_apply δ ν
    have hcoordinate : Continuous (fun x => P.inducingSubgroupCoordinate x) :=
      (continuous_subtype_val.comp hq.continuous).subtype_mk _
    have hv : Continuous (fun x => (P.inducingSubgroupCoordinate x, v)) :=
      hcoordinate.prodMk continuous_const
    have h := hact.comp hv
    exact h
  apply ((f.continuous.comp ht.continuous).smul hδ).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (ht.isCompact_preimage f.hasCompactSupport)
  intro x hx
  have h0 : f (t x) = 0 := by
    by_contra hn
    exact hx (subset_tsupport f hn)
  change f (t x) • P.inducingRep δ ν (P.inducingSubgroupCoordinate x) = 0
  rw [h0, zero_smul]

/-- The tested orbit integral in inducing coordinates, evaluated on a vector
before taking the inner integral. -/
theorem exists_pos_map_and_integral_inducingSliceVector
    (μ : Measure R.zeroGroup) [IsHaarMeasure μ] [IsHaarMeasure μL] [IsHaarMeasure μN] :
    ∃ c : ℝ≥0, 0 < c ∧
      μ = c • Measure.map P.inducingSliceCompactMul ((μL.prod μN).prod R.maximalCompactHaar) ∧
      ∀ (f : C_c(R.zeroGroup, ℂ)) (F : P.normalizedInductionSmooth δ ν) (k : R.maximalCompact),
        (∫ g : R.zeroGroup, f g • F.1 ((g : G)⁻¹ * k) ∂μ) =
          (c : ℝ) • ∫ k', ∫ x : P.leviSlice × P.nilradicalSubgroup,
            f ((R.maximalCompactZeroGroupEquiv k : R.zeroGroup) *
              (P.inducingSliceHomeomorph x : R.zeroGroup) *
              (R.maximalCompactZeroGroupEquiv k' : R.zeroGroup)⁻¹) •
            P.inducingRep δ ν (P.inducingSubgroupCoordinate x) (F.1 k')
              ∂(μL.prod μN) ∂R.maximalCompactHaar := by
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  let := R.locallyCompactSpace
  let := R.secondCountableTopology
  let : SecondCountableTopology P.leviSlice :=
    TopologicalSpace.Subtype.secondCountableTopology (P.leviSlice : Set R.zeroGroup)
  let : SecondCountableTopology P.nilradicalSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.nilradicalSubgroup : Set G)
  let : LocallyCompactSpace P.leviSlice := P.isClosed_leviSlice.locallyCompactSpace
  have hN : IsClosed (P.nilradicalSubgroup : Set G) := by
    convert P.isClosed_contractUnits.preimage R.isEmbedding.continuous using 1
    ext n
    exact P.toUnits_mem_contractUnits_iff.symm
  let : LocallyCompactSpace P.nilradicalSubgroup := hN.locallyCompactSpace
  let : R.maximalCompactHaar.IsInvInvariant :=
    Langlands.HarmonicAnalysis.Distribution.RenardHecke.isInvInvariant_of_compact _
  obtain ⟨c, hc, hμ, -⟩ := P.exists_pos_eq_smul_map_inducingSliceCompactMul μ μL μN
  refine ⟨c, hc, hμ, ?_⟩
  intro f F k
  let e (k' : R.maximalCompact) : R.zeroGroup := R.maximalCompactZeroGroupEquiv k'
  let W (g : R.zeroGroup) := f g • F.1 ((g : G)⁻¹ * k)
  let A (x : (P.leviSlice × P.nilradicalSubgroup) × R.maximalCompact) :=
    W (e k * P.inducingSliceCompactMul x)
  let m := μL.prod μN
  let : SFinite m := MeasureTheory.Measure.prod.instSFinite
  let dk := R.maximalCompactHaar
  have hW : Continuous W := f.continuous.smul
    ((P.continuous_of_mem_normalizedInductionSmooth F.2).comp
      (continuous_subtype_val.inv.mul continuous_const))
  have hWI : Integrable W μ := hW.integrable_of_hasCompactSupport f.hasCompactSupport.smul_right
  have hShift : Integrable (fun g => W (e k * g)) μ :=
    ((measurePreserving_mul_left μ (e k)).integrable_comp hWI.aestronglyMeasurable).mpr hWI
  have hm := P.continuous_inducingSliceCompactMul.measurable
  have hMap : Integrable (fun g => W (e k * g)) ((m.prod dk).map P.inducingSliceCompactMul) := by
    rw [hμ] at hShift
    exact (integrable_smul_measure
      (ENNReal.coe_ne_zero.mpr hc.ne') ENNReal.coe_ne_top).mp hShift
  have hA : Integrable A (m.prod dk) := hMap.comp_measurable hm
  have hcov (x : P.leviSlice × P.nilradicalSubgroup) (k' : R.maximalCompact) :
      A (x, k'⁻¹) =
        f (e k * (P.inducingSliceHomeomorph x : R.zeroGroup) * (e k')⁻¹) •
          P.inducingRep δ ν (P.inducingSubgroupCoordinate x) (F.1 k') := by
    have he (r : R.maximalCompact) : (e r : G) = r :=
      R.coe_maximalCompactZeroGroupEquiv r
    have hq : ((P.inducingSliceHomeomorph x : R.zeroGroup) : G) =
        (P.inducingSubgroupCoordinate x : G) := rfl
    have hei : e k'⁻¹ = (e k')⁻¹ := by
      exact congrArg Subtype.val (map_inv R.maximalCompactZeroGroupEquiv k')
    change f (e k * ((P.inducingSliceHomeomorph x : R.zeroGroup) * e k'⁻¹)) •
        F.1 (((e k * ((P.inducingSliceHomeomorph x : R.zeroGroup) * e k'⁻¹) :
          R.zeroGroup) : G)⁻¹ * k) = _
    rw [hei, ← mul_assoc, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, he, he, hq]
    have harg :
        (((k : G) * P.inducingSubgroupCoordinate x * (k' : G)⁻¹)⁻¹ * k) =
          (k' : G) * ((P.inducingSubgroupCoordinate x)⁻¹ : P.inducingSubgroup) := by
      rw [Subgroup.coe_inv]
      group
    rw [harg, P.apply_mul_inducing_of_mem_normalizedInductionSmooth δ ν F.2, inv_inv]
  calc
    (∫ g, W g ∂μ) = ∫ g, W (e k * g) ∂μ :=
      (integral_mul_left_eq_self (μ := μ) W (e k)).symm
    _ = (c : ℝ) • ∫ x, A x ∂(m.prod dk) := by
      rw [hμ, integral_smul_nnreal_measure, integral_map hm.aemeasurable hMap.aestronglyMeasurable]
      rfl
    _ = (c : ℝ) • ∫ k', ∫ x, A (x, k') ∂m ∂dk := by rw [integral_prod_symm A hA]
    _ = (c : ℝ) • ∫ k', ∫ x, A (x, k'⁻¹) ∂m ∂dk := by
      rw [integral_inv_eq_self (fun k' => ∫ x, A (x, k') ∂m) dk]
    _ = _ := by
      simp_rw [hcov]
      rfl

/-- In the compact picture, the tested orbit integral of a smooth induced vector is given by
the compact kernel, with the same positive scalar as the forward Haar formula. -/
theorem exists_pos_map_and_integral_inducedCompactPictureKernel [FiniteDimensional ℂ δ.Space]
    (μ : Measure R.zeroGroup) [IsHaarMeasure μ] [IsHaarMeasure μL] [IsHaarMeasure μN] :
    ∃ c : ℝ≥0, 0 < c ∧
      μ = c • Measure.map P.inducingSliceCompactMul ((μL.prod μN).prod R.maximalCompactHaar) ∧
      ∀ (f : C_c(R.zeroGroup, ℂ)) (F : P.normalizedInductionSmooth δ ν) (k : R.maximalCompact),
        (∫ g : R.zeroGroup, f g • F.1 ((g : G)⁻¹ * k) ∂μ) =
          (c : ℝ) • ∫ k', P.inducedCompactPictureKernel δ ν μL μN f (k, k') (F.1 k')
            ∂R.maximalCompactHaar := by
  obtain ⟨c, hc, hμ, h⟩ := P.exists_pos_map_and_integral_inducingSliceVector δ ν μL μN μ
  refine ⟨c, hc, hμ, fun f F k => ?_⟩
  rw [h f F k]
  congr 1
  apply integral_congr_ae
  filter_upwards with k'
  rw [P.inducedCompactPictureKernel_apply δ ν μL μN]
  let ev := ContinuousLinearMap.apply ℂ δ.Space (F.1 k')
  have hI := P.integrable_inducedKernel_section δ ν μL μN f k k'
  exact ev.integral_comp_comm hI

/-- In the compact picture, the tested orbit integral is the compact kernel integral
multiplied by a positive Haar scalar. -/
theorem exists_pos_integral_inducedCompactPictureKernel [FiniteDimensional ℂ δ.Space]
    (μ : Measure R.zeroGroup) [IsHaarMeasure μ] [IsHaarMeasure μL] [IsHaarMeasure μN] :
    ∃ c : ℝ≥0, 0 < c ∧
      ∀ (f : C_c(R.zeroGroup, ℂ)) (F : P.normalizedInductionSmooth δ ν) (k : R.maximalCompact),
        (∫ g : R.zeroGroup, f g • F.1 ((g : G)⁻¹ * k) ∂μ) =
          (c : ℝ) • ∫ k', P.inducedCompactPictureKernel δ ν μL μN f (k, k') (F.1 k')
            ∂R.maximalCompactHaar := by
  obtain ⟨c, hc, _, h⟩ := P.exists_pos_map_and_integral_inducedCompactPictureKernel δ ν μL μN μ
  exact ⟨c, hc, h⟩

end Langlands.RealReductive.ParabolicPair
