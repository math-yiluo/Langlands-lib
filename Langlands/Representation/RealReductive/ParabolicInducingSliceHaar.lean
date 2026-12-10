import Langlands.Analysis.Local.CompactFactorizationHaar
import Langlands.Representation.RealReductive.CentralizerRealReductiveProof
import Langlands.Representation.RealReductive.ParabolicInducingSlice
import Langlands.Representation.RealReductive.ZeroGroupHaar

/-! # Haar measure in parabolic coordinates on the zero group -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open Langlands.LinearLieGroup Langlands.Shimura
open scoped NNReal

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- Multiplication in Levi, nilradical, and compact coordinates, valued in the zero group. -/
def inducingSliceCompactMul (x : (P.leviSlice × P.nilradicalSubgroup) × R.maximalCompact) :
    R.zeroGroup :=
  (P.inducingSliceHomeomorph x.1 : R.zeroGroup) * R.maximalCompactZeroGroupEquiv x.2

@[simp] theorem coe_inducingSliceCompactMul
    (x : (P.leviSlice × P.nilradicalSubgroup) × R.maximalCompact) :
    (P.inducingSliceCompactMul x : G) = (x.1.1.1 : G) * x.1.2 * x.2 :=
  rfl

theorem continuous_inducingSliceCompactMul : Continuous P.inducingSliceCompactMul :=
  ((continuous_subtype_val.comp P.inducingSliceHomeomorph.continuous).comp continuous_fst).mul
    ((continuous_subtype_val.comp R.maximalCompactZeroGroupEquiv.continuous).comp continuous_snd)

variable
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]

/-- The product of Levi and nilradical measures in `z n` coordinates. -/
def inducingSliceHaar (μL : Measure P.leviSlice) (μN : Measure P.nilradicalSubgroup) :
    Measure P.inducingSlice :=
  (μL.prod μN).map P.inducingSliceHomeomorph

/-- In `z n` coordinates, the product of left Haar measures is left Haar on the inducing slice. -/
theorem isHaarMeasure_inducingSliceHaar (μL : Measure P.leviSlice)
    (μN : Measure P.nilradicalSubgroup) [IsHaarMeasure μL] [IsHaarMeasure μN] :
    IsHaarMeasure (P.inducingSliceHaar μL μN) := by
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  let := R.locallyCompactSpace
  let := R.secondCountableTopology
  let : SecondCountableTopology P.leviSlice :=
    TopologicalSpace.Subtype.secondCountableTopology (P.leviSlice : Set R.zeroGroup)
  let : SecondCountableTopology P.nilradicalSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.nilradicalSubgroup : Set G)
  have hN : IsClosed (P.nilradicalSubgroup : Set G) := by
    convert P.isClosed_contractUnits.preimage R.isEmbedding.continuous using 1
    ext n
    exact P.toUnits_mem_contractUnits_iff.symm
  let : LocallyCompactSpace P.leviSlice := P.isClosed_leviSlice.locallyCompactSpace
  let : LocallyCompactSpace P.nilradicalSubgroup := hN.locallyCompactSpace
  let e := P.inducingSliceHomeomorph
  let σ := P.inducingSliceHaar μL μN
  let : IsFiniteMeasureOnCompacts σ := IsFiniteMeasureOnCompacts.map _ e
  let : IsOpenPosMeasure σ := e.continuous.isOpenPosMeasure_map e.surjective
  refine { map_mul_left_eq_self := fun p => ?_ }
  let q := e.symm p
  let conjN (z : P.leviSlice) : P.nilradicalSubgroup :=
    ⟨(z.1 : G)⁻¹ * q.2 * (z.1 : G), by
      simpa only [inv_inv] using (centralizerRealReductive 𝔸 G R P).2.2.1
        ((z.1 : G)⁻¹) (P.leviSubgroup.inv_mem z.2) (q.2 : G) q.2.2⟩
  let shift (x : P.leviSlice × P.nilradicalSubgroup) : P.leviSlice × P.nilradicalSubgroup :=
    (q.1 * x.1, conjN x.1 * x.2)
  have hz : Continuous (fun z : P.leviSlice => (z.1 : G)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hConj : Continuous conjN :=
    ((hz.inv.mul continuous_const).mul hz).subtype_mk _
  have hs : MeasurePreserving shift (μL.prod μN) (μL.prod μN) :=
    (measurePreserving_mul_left μL q.1).skew_product
      ((hConj.comp continuous_fst).mul continuous_snd).measurable
      (Filter.Eventually.of_forall fun z => map_mul_left_eq_self μN (conjN z))
  have he : (p * ·) ∘ e = e ∘ shift := by
    funext x
    change p * e x = e (shift x)
    calc
      p * e x = e q * e x := congrArg (· * e x) (e.apply_symm_apply p).symm
      _ = e (shift x) := by
        apply Subtype.ext
        apply Subtype.ext
        change ((e q : R.zeroGroup) : G) * ((e x : R.zeroGroup) : G) =
          ((e (shift x) : R.zeroGroup) : G)
        simp only [e, coe_inducingSliceHomeomorph_apply, shift, conjN, Subgroup.coe_mul]
        group
  change Measure.map (p * ·) ((μL.prod μN).map e) = (μL.prod μN).map e
  rw [Measure.map_map (measurable_const_mul _) e.measurable, he,
    ← Measure.map_map e.measurable hs.measurable, hs.map_eq]

/-- Haar measure on the zero group is a positive multiple of the image of the product of
Levi, nilradical and probability Haar measures under `(z,n,k) ↦ z n k`. For an inner-type
group the inverted coordinates `(z,n,k) ↦ k⁻¹ n⁻¹ z⁻¹` have the same scalar. -/
theorem exists_pos_eq_smul_map_inducingSliceCompactMul (μ : Measure R.zeroGroup)
    (μL : Measure P.leviSlice) (μN : Measure P.nilradicalSubgroup)
    [IsHaarMeasure μ] [IsHaarMeasure μL] [IsHaarMeasure μN] :
    ∃ c : ℝ≥0, 0 < c ∧
      μ = c • Measure.map P.inducingSliceCompactMul ((μL.prod μN).prod R.maximalCompactHaar) ∧
      (R.IsInnerType → μ = c • Measure.map (fun x => (P.inducingSliceCompactMul x)⁻¹)
        ((μL.prod μN).prod R.maximalCompactHaar)) := by
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  let := R.secondCountableTopology
  let : SecondCountableTopology P.nilradicalSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.nilradicalSubgroup : Set G)
  let K₀ := R.maximalCompact.subgroupOf R.zeroGroup
  let eK := R.maximalCompactZeroGroupEquiv
  have hK : IsCompact (K₀ : Set R.zeroGroup) :=
    isCompact_iff_compactSpace.mpr eK.toHomeomorph.compactSpace
  have hQK (g : R.zeroGroup) : ∃ q ∈ P.inducingSlice, ∃ k ∈ K₀, g = q * k := by
    obtain ⟨k, z, n, h⟩ := P.exists_eq_compact_mul_leviSlice_mul_nilradical g⁻¹
    let q₀ := P.inducingSliceHomeomorph (z, n)
    let k₀ := eK k
    have he : g⁻¹ = (k₀ : R.zeroGroup) * (q₀ : R.zeroGroup) := by
      apply Subtype.ext
      change ((g⁻¹ : R.zeroGroup) : G) = ((k₀ : R.zeroGroup) : G) * ((q₀ : R.zeroGroup) : G)
      simpa only [k₀, eK, R.coe_maximalCompactZeroGroupEquiv, q₀,
        P.coe_inducingSliceHomeomorph_apply, mul_assoc] using h.symm
    exact ⟨(q₀⁻¹ : P.inducingSlice), (q₀⁻¹).2, (k₀⁻¹ : K₀), (k₀⁻¹).2, by
      simpa only [mul_inv_rev, inv_inv, Subgroup.coe_inv] using congrArg Inv.inv he⟩
  let σ := P.inducingSliceHaar μL μN
  let κ := R.maximalCompactHaar.map eK
  let : IsHaarMeasure σ := P.isHaarMeasure_inducingSliceHaar μL μN
  let : IsHaarMeasure κ := eK.isHaarMeasure_map R.maximalCompactHaar
  obtain ⟨c, hc, hμ⟩ := Langlands.CompactFactorization.exists_pos_eq_smul_map_mul_prod μ
    P.inducingSlice P.isClosed_inducingSlice K₀ hK hQK σ κ
  have hmeK : Measurable eK := eK.continuous.measurable
  have hProd : σ.prod κ = Measure.map (Prod.map P.inducingSliceHomeomorph eK)
      ((μL.prod μN).prod R.maximalCompactHaar) :=
    Measure.map_prod_map _ _ P.inducingSliceHomeomorph.measurable hmeK
  have hm : Measurable (fun p : P.inducingSlice × K₀ => (p.1 : R.zeroGroup) * p.2) :=
    (measurable_subtype_coe.comp measurable_fst).mul (measurable_subtype_coe.comp measurable_snd)
  rw [hProd, Measure.map_map hm
    (P.inducingSliceHomeomorph.measurable.prodMap hmeK)] at hμ
  change μ = c • Measure.map P.inducingSliceCompactMul
    ((μL.prod μN).prod R.maximalCompactHaar) at hμ
  refine ⟨c, hc, hμ, fun hR => ?_⟩
  let : μ.IsInvInvariant := R.isInvInvariant_zeroGroup_haar hR μ
  have hi := congrArg (Measure.map (Inv.inv : R.zeroGroup → R.zeroGroup)) hμ
  rwa [map_inv_eq_self μ, Measure.map_smul c measurable_inv.aemeasurable,
    Measure.map_map measurable_inv P.continuous_inducingSliceCompactMul.measurable] at hi

end Langlands.RealReductive.ParabolicPair
