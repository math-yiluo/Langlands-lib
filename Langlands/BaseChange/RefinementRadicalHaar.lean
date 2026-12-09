import Langlands.Analysis.Local.LeftQuotientProduct
import Langlands.BaseChange.TwistedOrbitalFibreIntegration
import Langlands.Representation.Parabolic.FlattenedJacquetComparisonProof

/-! # Normalized Haar measure on a refined unipotent radical -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear Geometric Langlands.Parabolic MeasureTheory MeasureTheory.Measure TwistedVanDijk
open scoped ENNReal NNReal

universe u

section Coordinates

variable {F : Type u} [CommRing F] [TopologicalSpace F] [IsTopologicalRing F]
  {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)

private def leviPreimageProduct (H : Subgroup (B.Levi F)) :
    H × B.unipotentSubgroup F ≃ₜ leviPreimage F B H where
  toFun x :=
    let p := parabolicProduct B (x.1.val, x.2)
    ⟨p.val, (mem_leviPreimage_iff F B H p.val).mpr
      ⟨p.property, (leviProjection_parabolicProduct B (x.1.val, x.2)).symm ▸ x.1.property⟩⟩
  invFun x := (preimageProjection F B H x,
    parabolicUnipotentPart B (preimageInParabolic F B H x))
  left_inv x := by
    have h := (parabolicProductEquiv (R := F) B).left_inv (x.1.val, x.2)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (congrArg (fun p : B.Levi F × B.unipotentSubgroup F => p.2) h)
  right_inv x := by
    have h := (parabolicProductEquiv (R := F) B).right_inv (preimageInParabolic F B H x)
    exact Subtype.ext (congrArg (fun p : B.parabolic F => p.val) h)
  continuous_toFun := (continuous_subtype_val.comp
    ((continuous_parabolicProduct (R := F) B).comp
      (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd))).subtype_mk _
  continuous_invFun := (preimageProjectionContinuous F B H).continuous.prodMk
    ((continuous_parabolicUnipotentPart (R := F) B).comp (continuous_subtype_val.subtype_mk _))

/-- Multiply the embedded product of the inner radicals by the outer radical. -/
def refinementRadicalProductHomeomorph :
    (∀ i, (S i).unipotentSubgroup F) × B.unipotentSubgroup F ≃ₜ
      (B.flatten S).unipotentSubgroup F :=
  let e := (QuotientIntegration.piSubgroupHomeomorph
    (fun i => (S i).unipotentSubgroup F)).symm.toHomeomorph
  let h := flattenedUnipotentComparison F n B S
  (e.prodCongr (Homeomorph.refl _)).trans <|
    (leviPreimageProduct B (refinedUnipotent F B S)).trans <|
      Homeomorph.setCongr (congrArg (fun H : Subgroup (GeneralLinear n F) =>
        (H : Set (GeneralLinear n F))) h)

@[simp]
theorem refinementRadicalProductHomeomorph_val
    (x : (∀ i, (S i).unipotentSubgroup F) × B.unipotentSubgroup F) :
    (refinementRadicalProductHomeomorph B S x).val =
      B.leviEmbedding F (fun i => (x.1 i).val) * x.2.val := rfl

end Coordinates

section Haar

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  (B : BlockShape n) (S : BlockRefinement B)
  [∀ i : Fin B.length, MeasurableSpace (GeneralLinear (B.size i) F)]
  [∀ i : Fin B.length, BorelSpace (GeneralLinear (B.size i) F)]

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  unipotentSubgroup_secondCountable unipotentSubgroup_locallyCompact

set_option quotPrecheck false in
local notation "D" => (∀ i, (S i).unipotentSubgroup F) × B.unipotentSubgroup F
local notation "U" => BlockShape.unipotentSubgroup (B.flatten S) F
local notation "μ₀" => orbitalDescentRadicalHaar (E := F) B
local notation "μ₁" => Measure.pi (fun i : Fin B.length => orbitalDescentRadicalHaar (E := F) (S i))
local notation "μ" => Measure.prod μ₁ μ₀

private theorem refinementRadicalProduct_isHaarMeasure :
    IsHaarMeasure (Measure.map (refinementRadicalProductHomeomorph B S) μ) := by
  let e := refinementRadicalProductHomeomorph (F := F) B S
  let : IsHaarMeasure μ₁ := Measure.pi.isHaarMeasure _
  have : IsFiniteMeasureOnCompacts (Measure.map e μ) := IsFiniteMeasureOnCompacts.map μ e
  have : IsOpenPosMeasure (Measure.map e μ) :=
    e.continuous.isOpenPosMeasure_map e.surjective
  have : IsMulLeftInvariant (Measure.map e μ) := by
    refine ⟨fun g => ?_⟩
    obtain ⟨x₀, rfl⟩ := e.surjective g
    let c (v : ∀ i, (S i).unipotentSubgroup F) : B.unipotentSubgroup F :=
      let m := B.leviEmbedding F (fun i => (v i).val)
      ⟨m⁻¹ * x₀.2.val * m,
        leviEmbedding_conj_mem_unipotentSubgroup B (fun i => (v i).val) x₀.2.property⟩
    have hc : Continuous c := by
      have hm : Continuous fun v : ∀ i, (S i).unipotentSubgroup F =>
          B.leviEmbedding F (fun i => (v i).val) :=
        (B.leviEmbeddingContinuous F).continuous.comp
          (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
      exact ((hm.inv.mul continuous_const).mul hm).subtype_mk _
    have hT : MeasurePreserving (fun x : D => (x₀.1 * x.1, c x.1 * x.2)) μ μ :=
      MeasurePreserving.skew_product (measurePreserving_mul_left μ₁ x₀.1)
        ((hc.comp continuous_fst).mul continuous_snd).measurable
        (.of_forall fun v => map_mul_left_eq_self μ₀ (c v))
    have hcomp : (fun y : U => e x₀ * y) ∘ e =
        e ∘ (fun x : D => (x₀.1 * x.1, c x.1 * x.2)) := by
      funext x
      apply Subtype.ext
      simp only [e, Function.comp_apply, Subgroup.coe_mul, refinementRadicalProductHomeomorph_val]
      rw [show (fun i => ((x₀.1 * x.1) i).val) =
        (fun i => (x₀.1 i).val) * (fun i => (x.1 i).val) from rfl, map_mul]
      dsimp only [c]
      group
    rw [Measure.map_map (measurable_const_mul _) e.continuous.measurable,
      hcomp, ← Measure.map_map e.continuous.measurable hT.measurable, hT.map_eq]
  exact {}

/-- The product of volume-one radical Haar measures gives the flattened volume-one Haar
measure under the multiplication chart. -/
def RefinementRadicalHaarStatement : Prop :=
  MeasurePreserving (refinementRadicalProductHomeomorph B S) μ
    (orbitalDescentRadicalHaar (E := F) (B.flatten S))

set_option maxHeartbeats 800000 in
theorem refinementRadicalHaar : RefinementRadicalHaarStatement (F := F) B S := by
  let e := refinementRadicalProductHomeomorph (F := F) B S
  let : IsHaarMeasure μ₁ := Measure.pi.isHaarMeasure _
  let : (Measure.map e μ).IsHaarMeasure := refinementRadicalProduct_isHaarMeasure B S
  let C : Set U := {u | u.val ∈ integralGL F n}
  have hopen : IsOpen C := (isOpen_integralGL n).preimage continuous_subtype_val
  have hpre : e ⁻¹' C =
      Set.pi Set.univ (fun i : Fin B.length =>
        {v : (S i).unipotentSubgroup F | v.val ∈ integralGL F (B.size i)}) ×ˢ
        {u : B.unipotentSubgroup F | u.val ∈ integralGL F n} := by
    ext x
    simpa only [C, e, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ_pi,
      refinementRadicalProductHomeomorph_val] using
      (leviEmbedding_mul_mem_integralGL_iff B (fun i => (x.1 i).val) x.2)
  have hμ : (Measure.map e μ) C = 1 := by
    rw [Measure.map_apply e.continuous.measurable hopen.measurableSet, hpre,
      Measure.prod_prod, Measure.pi_pi, orbitalDescentRadicalHaar_integral]
    simp only [orbitalDescentRadicalHaar_integral, Finset.prod_const_one, one_mul]
  let ν := orbitalDescentRadicalHaar (E := F) (B.flatten S)
  have hν : ν C = 1 := orbitalDescentRadicalHaar_integral (B.flatten S)
  have h := isMulLeftInvariant_eq_smul (Measure.map e μ) ν
  have hc : haarScalarFactor (Measure.map e μ) ν = 1 := by
    have hC := congrArg (fun m : Measure U => m C) h
    simp only [Measure.smul_apply, hμ, hν, ENNReal.smul_def, smul_eq_mul, mul_one] at hC
    exact_mod_cast hC.symm
  exact ⟨e.continuous.measurable, by rw [h, hc, one_smul]⟩

end Haar

end Langlands.BaseChange
