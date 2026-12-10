import Langlands.Representation.RealReductive.ParabolicLeviRegularity

/-! # The nilradical Lang substitution over the Levi slice -/

noncomputable section

open Function MeasureTheory MeasureTheory.Measure Module Set
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (P : ParabolicPair R)

theorem continuous_nilradicalLangJacobian : Continuous P.nilradicalLangJacobian := by
  have h (X : P.nilradical) : Continuous (fun z : P.leviSubgroup => P.nilradicalLangLinear z X) := by
    apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    change Continuous (fun z : P.leviSubgroup => (P.nilradicalLangLinear z X : A))
    simp only [nilradicalLangLinear, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
      Submodule.coe_sub, P.coe_nilradicalLeviAd, unitConjugation_apply, Subgroup.coe_inv, map_inv,
      inv_inv]
    have hU := R.isEmbedding.continuous.comp (continuous_subtype_val :
      Continuous (fun z : P.leviSubgroup => (z : G)))
    have h₁ := Units.continuous_val.comp hU
    have h₂ := Units.continuous_val.comp hU.inv
    exact ((h₂.mul continuous_const).mul h₁).sub continuous_const
  let d := finrank ℝ P.nilradical
  let b := Module.finBasis ℝ P.nilradical
  have hmat : Continuous (fun z => LinearMap.toMatrix b b (P.nilradicalLangLinear z)) := by
    have he (f : Module.End ℝ P.nilradical) :
        LinearMap.toMatrix b b f = b.toMatrix (f ∘ b) := by
      ext i j
      rw [LinearMap.toMatrix_apply, Basis.toMatrix_apply, Function.comp_apply]
    simp_rw [he]
    exact b.continuous_toMatrix.comp (continuous_pi fun i => h (b i))
  have hdet : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => M.det) := by
    simp only [Matrix.det_apply]
    fun_prop
  change Continuous (fun z : P.leviSubgroup => |LinearMap.det (P.nilradicalLangLinear z)|)
  simp_rw [← LinearMap.det_toMatrix b]
  exact (hdet.comp hmat).abs

/-- The nilradical Lang substitution with the Levi slice variable retained. -/
def leviNilradicalLangMap (x : P.leviSlice × P.nilradicalSubgroup) :
    P.leviSlice × P.nilradicalSubgroup :=
  (x.1, P.nilradicalLangMap ⟨(x.1 : R.zeroGroup), x.1.property⟩ x.2)

theorem continuous_leviNilradicalLangMap : Continuous P.leviNilradicalLangMap := by
  have hz : Continuous (fun x : P.leviSlice × P.nilradicalSubgroup => ((x.1 : R.zeroGroup) : G)) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
  have hn : Continuous (fun x : P.leviSlice × P.nilradicalSubgroup => (x.2 : G)) :=
    continuous_subtype_val.comp continuous_snd
  have hl : Continuous (fun x => (P.leviNilradicalLangMap x).2) := by
    apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    change Continuous (fun x : P.leviSlice × P.nilradicalSubgroup =>
      (P.nilradicalLangMap ⟨(x.1 : R.zeroGroup), x.1.property⟩ x.2 : G))
    simp only [P.coe_nilradicalLangMap]
    exact ((hz.inv.mul hn).mul hz).mul hn.inv
  exact continuous_fst.prodMk hl

/-- The nilradical Lang Jacobian as an extended nonnegative density on the Levi slice. -/
def leviNilradicalLangDensity (z : P.leviSlice) : ℝ≥0∞ :=
  ENNReal.ofReal (P.nilradicalLangJacobian ⟨(z : R.zeroGroup), z.property⟩)

theorem continuous_leviNilradicalLangDensity : Continuous P.leviNilradicalLangDensity :=
  ENNReal.continuous_ofReal.comp (P.continuous_nilradicalLangJacobian.comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))

/-- Weighting the Levi measure by the nilradical Lang Jacobian makes the substitution
measure preserving for the product with nilradical Haar measure. -/
theorem measurePreserving_leviNilradicalLangMap (hR : R.IsConnectedRealPoints)
    [MeasurableSpace P.leviSlice] [BorelSpace P.leviSlice]
    [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
    (μL : Measure P.leviSlice) [IsHaarMeasure μL]
    (μN : Measure P.nilradicalSubgroup) [IsHaarMeasure μN] :
    MeasurePreserving P.leviNilradicalLangMap
      ((μL.withDensity P.leviNilradicalLangDensity).prod μN) (μL.prod μN) := by
  let := R.secondCountableTopology
  let : SecondCountableTopology R.zeroGroup :=
    TopologicalSpace.Subtype.secondCountableTopology (R.zeroGroup : Set G)
  let : SecondCountableTopology P.nilradicalSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.nilradicalSubgroup : Set G)
  let : LocallyCompactSpace P.nilradicalSubgroup :=
    P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let : SecondCountableTopology P.leviSlice :=
    TopologicalSpace.Subtype.secondCountableTopology (P.leviSlice : Set R.zeroGroup)
  have hF := P.continuous_leviNilradicalLangMap.measurable
  refine ⟨hF, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs), Measure.prod_apply hs,
    lintegral_withDensity_eq_lintegral_mul _ P.continuous_leviNilradicalLangDensity.measurable
      (measurable_measure_prodMk_left (hF hs))]
  apply lintegral_congr_ae
  filter_upwards [P.ae_isRegular_leviSlice hR μL] with z hz
  let z' : P.leviSubgroup := ⟨(z : R.zeroGroup), z.property⟩
  let e := P.nilradicalLangHomeomorph hR z' hz
  let s' := Prod.mk z ⁻¹' s
  have hs' : MeasurableSet s' := measurable_prodMk_left hs
  have hmap : ((P.leviNilradicalLangDensity z) • μN).map e = μN := by
    change ((ENNReal.ofReal (P.nilradicalLangJacobian z')) • μN).map e = μN
    rw [← P.map_nilradicalLangHomeomorph_symm μN hR z' hz,
      Measure.map_map e.continuous.measurable e.symm.continuous.measurable]
    simp only [Function.comp_def, Homeomorph.apply_symm_apply, Measure.map_id']
  have he : Prod.mk z ⁻¹' (P.leviNilradicalLangMap ⁻¹' s) = e ⁻¹' s' := by
    ext u
    simp only [mem_preimage, leviNilradicalLangMap, s', e, P.nilradicalLangHomeomorph_apply]
    rfl
  change P.leviNilradicalLangDensity z * μN (Prod.mk z ⁻¹' (P.leviNilradicalLangMap ⁻¹' s)) = μN s'
  rw [he, ← smul_eq_mul, ← Measure.smul_apply, ← Measure.map_apply e.continuous.measurable hs', hmap]

end Langlands.RealReductive.ParabolicPair
