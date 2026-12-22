import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallUnfolding
import Langlands.Representation.RealReductive.ParabolicInducingSliceHaar
import Langlands.Representation.RealReductive.LeviGroup
import Langlands.Representation.RealReductive.ZeroGroupCentre
import Langlands.Representation.RealReductive.LanglandsDecompositionReduction
import Langlands.Representation.RealReductive.SphericalXiReflection

/-! # Opposite radical integration on the zero group -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open Langlands.RealReductive Langlands.LinearLieGroup Langlands.Shimura
open MeasureTheory MeasureTheory.Measure
open scoped NNReal

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- Coordinates on the zero group transverse to the common Levi. -/
def radicalCompact (x : P.nilradicalSubgroup × R.maximalCompact) : R.zeroGroup :=
  ⟨(x.1 : G) * x.2, R.zeroGroup.mul_mem (P.nilradicalSubgroup_le_zeroGroup x.1.2)
    (R.maximalCompact_le_zeroGroup x.2.2)⟩

theorem continuous_radicalCompact : Continuous (radicalCompact P) :=
  ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

private def cartanZero (R : RealReductiveGroup 𝔸 G) : R.zeroGroup ≃ₜ* R.zeroGroup where
  toFun g := ⟨R.cartan g, R.cartan_mem_zeroGroup g.2⟩
  invFun g := ⟨R.cartan g, R.cartan_mem_zeroGroup g.2⟩
  left_inv g := Subtype.ext (R.cartan_cartan g)
  right_inv g := Subtype.ext (R.cartan_cartan g)
  map_mul' g h := Subtype.ext (map_mul R.cartan (g : G) (h : G))
  continuous_toFun := (R.continuous_cartan.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (R.continuous_cartan.comp continuous_subtype_val).subtype_mk _

private def cartanSlice : P.leviSlice ≃ₜ* P.leviSlice where
  toFun g := ⟨cartanZero R g, P.cartan_mem_leviSubgroup g.2⟩
  invFun g := ⟨cartanZero R g, P.cartan_mem_leviSubgroup g.2⟩
  left_inv g := Subtype.ext (Subtype.ext (R.cartan_cartan g.val.val))
  right_inv g := Subtype.ext (Subtype.ext (R.cartan_cartan g.val.val))
  map_mul' g h := Subtype.ext (map_mul (cartanZero R) (g : R.zeroGroup) (h : R.zeroGroup))
  continuous_toFun := ((cartanZero R).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((cartanZero R).continuous.comp continuous_subtype_val).subtype_mk _

private theorem polar_slice (z : P.leviSlice) :
    ∃ k a : P.leviSlice, k.val.val ∈ R.maximalCompact ∧ cartanSlice P a = a⁻¹ ∧ z = k * a := by
  let L := P.leviGroup
  let g : P.leviSubgroup := ⟨z.val.val, z.property⟩
  obtain ⟨Φ, hΦ⟩ := (cartanDecomposition 𝔸 _ L).1
  obtain ⟨⟨k, X⟩, hg⟩ := Φ.surjective g
  rw [show Φ (k, X) = L.cartanMap (k, X) from congrFun hΦ _, L.cartanMap_apply] at hg
  have hk : k.val.val ∈ R.maximalCompact := by
    exact (show ∀ x : P.leviSubgroup, x ∈ P.leviGroup.maximalCompact →
        x.val ∈ R.maximalCompact by
      rw [P.leviGroup_maximalCompact]
      exact fun _ h => h) k.val k.property
  let b : P.leviSlice := ⟨⟨k.val.val, R.maximalCompact_le_zeroGroup hk⟩, k.val.property⟩
  let a := b⁻¹ * z
  have ha : a.val.val = (L.exp (X : L.lieAlgebra) : G) := by
    have he : (k.val.val : G) * (L.exp (X : L.lieAlgebra) : G) = z.val.val :=
      congrArg Subtype.val hg
    change k.val.val⁻¹ * z.val.val = _
    rw [← he, inv_mul_cancel_left]
  refine ⟨b, a, hk, ?_, by simp [a]⟩
  apply Subtype.ext
  apply Subtype.ext
  change R.cartan a.val.val = a.val.val⁻¹
  rw [ha]
  apply R.isEmbedding.injective
  rw [R.toUnits_cartan, R.cartanUnits_apply, map_inv, inv_inj]
  apply Units.ext
  change (L.dagger.units (L.toUnits (L.exp (X : L.lieAlgebra))) : 𝔸) =
    (L.toUnits (L.exp (X : L.lieAlgebra)) : 𝔸)
  rw [AlgebraInvolution.units_val, L.coe_toUnits_exp, involution_apply_exp, L.mem_pSpace.mp X.property]

section Haar

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

theorem rightInvariant_slice (ν : Measure P.leviSlice) [IsHaarMeasure ν] : IsMulRightInvariant ν := by
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  have : SecondCountableTopology P.leviSlice :=
    TopologicalSpace.Subtype.secondCountableTopology (P.leviSlice : Set R.zeroGroup)
  have : LocallyCompactSpace P.leviSlice := P.isClosed_leviSlice.locallyCompactSpace
  let C := (R.maximalCompact.subgroupOf R.zeroGroup).subgroupOf P.leviSlice
  have hC : IsCompact (C : Set P.leviSlice) :=
    P.isClosed_leviSlice.isClosedEmbedding_subtypeVal.isCompact_preimage
      (R.isClosed_zeroGroup.isClosedEmbedding_subtypeVal.isCompact_preimage R.isCompact_maximalCompact)
  refine ⟨fun z => ?_⟩
  obtain ⟨k, a, hk, ha, rfl⟩ := polar_slice P z
  have hi := Langlands.Aubert.General.modularCharacter_continuousMulEquiv (cartanSlice P) a
  rw [ha] at hi
  have hsq : modularCharacter a * modularCharacter a = 1 := by
    nth_rw 1 [← hi]
    rw [← map_mul, inv_mul_cancel, map_one]
  have hmod : modularCharacterFun a = 1 :=
    le_antisymm (mul_self_le_one_iff.mp hsq.le) (one_le_mul_self_iff.mp hsq.ge)
  have he : (fun g : P.leviSlice => g * (k * a)) = (· * a) ∘ (· * k) := by
    funext g
    exact (mul_assoc _ _ _).symm
  rw [he, ← Measure.map_map (measurable_mul_const a) (measurable_mul_const k),
    Langlands.CompactFactorization.map_mul_right_eq_self_of_mem ν C hC (k := k) hk,
    map_right_mul_eq_modularCharacterFun_smul ν a, hmod, one_smul]

variable [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]

set_option maxHeartbeats 600000 in
theorem leviChart_radicalCompact (ν : Measure P.leviSlice) (μ : Measure P.nilradicalSubgroup)
    [IsHaarMeasure ν] [IsHaarMeasure μ] :
    LeviChart P.leviSlice ν (μ.prod R.maximalCompactHaar) (radicalCompact P) := by
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  let := R.secondCountableTopology
  let := R.locallyCompactSpace
  have : SecondCountableTopology P.leviSlice :=
    TopologicalSpace.Subtype.secondCountableTopology (P.leviSlice : Set R.zeroGroup)
  have : LocallyCompactSpace P.leviSlice := P.isClosed_leviSlice.locallyCompactSpace
  have : SecondCountableTopology P.nilradicalSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.nilradicalSubgroup : Set G)
  have hN : IsClosed (P.nilradicalSubgroup : Set G) := by
    convert P.isClosed_contractUnits.preimage R.isEmbedding.continuous using 1
    ext n
    exact P.toUnits_mem_contractUnits_iff.symm
  have : LocallyCompactSpace P.nilradicalSubgroup := hN.locallyCompactSpace
  refine ⟨(continuous_radicalCompact P).measurable, ?_⟩
  let T := fun x : (P.nilradicalSubgroup × R.maximalCompact) × P.leviSlice =>
    x.2.val * radicalCompact P x.1
  have ht : Measurable T :=
    ((continuous_subtype_val.comp continuous_snd).mul
      ((continuous_radicalCompact P).comp continuous_fst)).measurable
  have hp := (Measure.measurePreserving_swap (μ := ν) (ν := μ.prod R.maximalCompactHaar)).comp
    (measurePreserving_prodAssoc ν μ R.maximalCompactHaar)
  have he : T ∘ Prod.swap ∘ MeasurableEquiv.prodAssoc = P.inducingSliceCompactMul := by
    funext x
    apply Subtype.ext
    exact (mul_assoc (x.1.1.val.val : G) (x.1.2 : G) (x.2 : G)).symm
  obtain ⟨c, hc, hm, _⟩ := P.exists_pos_eq_smul_map_inducingSliceCompactMul haar ν μ
  change IsHaarMeasure (Measure.map T ((μ.prod R.maximalCompactHaar).prod ν))
  rw [← hp.map_eq, Measure.map_map ht hp.measurable, he]
  have heq := congrArg (fun m : Measure R.zeroGroup => c⁻¹ • m) hm
  rw [inv_smul_smul₀ hc.ne'] at heq
  rw [← heq]
  exact IsHaarMeasure.nnreal_smul _ (inv_ne_zero hc.ne')

end Haar

variable [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]

set_option maxHeartbeats 600000 in
/-- The two radical integrals agree with the second measure transported by Cartan. -/
theorem integral_cartan_radical (μ : Measure P.nilradicalSubgroup) [IsHaarMeasure μ]
    {Φ : G → ℂ} (hc : Continuous Φ)
    (hl : ∀ h : P.leviSlice, ∀ g, Φ (h.val.val * g) = Φ g)
    (hr : ∀ g, ∀ k : R.maximalCompact, Φ (g * k.val) = Φ g) :
    (∫ n, Φ (R.cartan (n : G)) ∂μ) = ∫ n, Φ (n : G) ∂μ := by
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  let : MeasurableSpace R.zeroGroup := borel R.zeroGroup
  let : BorelSpace R.zeroGroup := ⟨rfl⟩
  have : SecondCountableTopology P.leviSlice :=
    TopologicalSpace.Subtype.secondCountableTopology (P.leviSlice : Set R.zeroGroup)
  have : LocallyCompactSpace P.leviSlice := P.isClosed_leviSlice.locallyCompactSpace
  let ν := (haar : Measure P.leviSlice)
  have : IsMulRightInvariant ν := rightInvariant_slice P ν
  have h := (leviChart_radicalCompact P ν μ).integral_eq P.isClosed_leviSlice
    (cartanZero R) (fun g => Subtype.ext (R.cartan_cartan g.val))
    (fun b => P.cartan_mem_leviSubgroup b.2) (f := fun z => Φ z.val)
    (hc.comp continuous_subtype_val).measurable (fun b z => hl b z.val)
  have hfst (f : P.nilradicalSubgroup → ℂ) (hf : Continuous f) :
      (∫ n, f n ∂μ) = ∫ x, f x.1 ∂μ.prod R.maximalCompactHaar := by
    have := R.isProbabilityMeasure_maximalCompactHaar
    have e := measurePreserving_fst (μ := μ) (ν := R.maximalCompactHaar)
    exact (congrArg (fun m => ∫ n, f n ∂m) e.map_eq.symm).trans
      (integral_map e.measurable.aemeasurable hf.aestronglyMeasurable)
  rw [hfst (fun n => Φ (R.cartan n)) (hc.comp (R.continuous_cartan.comp continuous_subtype_val)),
    hfst (fun n => Φ n) (hc.comp continuous_subtype_val)]
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    change Φ (R.cartan (x.1 : G)) = Φ (R.cartan ((x.1 : G) * x.2.val))
    rw [map_mul, (R.mem_maximalCompact _).mp x.2.property, hr]
  · apply integral_congr_ae
    filter_upwards with x
    exact hr _ x.2

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
