import Langlands.Endoscopy.Real.ProductRealEllipticTest
import Langlands.Representation.RealReductive.ComponentDiscreteSeries
import Langlands.Representation.RealReductive.ConnectedCompactCartan

/-! # Restriction of a regular character to the identity component -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open MeasureTheory RealReductive RealReductive.RealReductiveGroup Langlands.Archimedean
open scoped RealReductive

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  (hz : R.zeroGroup = ⊤) (ht : R.IsCompactCartan 𝔥) {μ : Measure R.zeroGroup}
  {π : HilbertRepresentation.{v,w} G} {Θ : R.zeroGroup → ℂ}

local notation "H" => Subgroup.connectedComponentOfOne G
local notation "D" => RealReductiveGroup.identityComponent R
local notation "𝔱" => R.identityComponentCartanSubalgebra 𝔥

/-- The point of the full ambient slice corresponding to a point of the component slice. -/
def componentPoint (hz : R.zeroGroup = ⊤) (x : (D).zeroGroup) : R.zeroGroup :=
  (R.fullSliceEquiv hz).symm ((x : H) : G)

include ht in
theorem componentPoint_mem_cartan (t : (D).cartanSubgroup 𝔱) :
    componentPoint hz t ∈ R.cartanSubgroup 𝔥 := by
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let e := (D).connectedCompactCartanEquiv (R.isCompactCartan_identityComponentCartanSubalgebra ht)
  exact R.mem_cartanSubgroup.mpr (R.identityComponentCompactCartanInclusion 𝔥 (e.symm t)).property.2

theorem regular_componentPoint_iff (x : (D).zeroGroup) :
    R.IsRegular (componentPoint hz x : G) ↔ (D).IsRegular (x : H) :=
  (R.isRegular_identityComponent_iff x).symm

variable [MeasurableSpace G] [BorelSpace G]

include ht in
private theorem component_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : R.zeroGroup → E) (hi : Integrable F μ) (h0 : ∀ g : R.zeroGroup, (g : G) ∉ H → F g = 0) :
    Integrable (F ∘ componentPoint hz) (R.componentSliceMeasure hz μ) ∧
      (∫ g, F g ∂μ) = ∫ x, F (componentPoint hz x) ∂R.componentSliceMeasure hz μ := by
  let e := R.fullSliceEquiv hz
  let m := μ.map e
  let mH := m.comap (Subgroup.subtype H)
  let φ := F ∘ e.symm
  have hm : MeasurePreserving e μ m := ⟨e.continuous.measurable,rfl⟩
  have he := e.toHomeomorph.measurableEmbedding
  have hH := R.isOpen_connectedComponentOfOne.measurableSet
  have htop := R.component_zeroGroup_top_of_lieSplitComponent_eq_bot
    (R.lieSplitComponent_eq_bot_of_isCompactCartan ht)
  have hme : MeasurableEmbedding (Subtype.val : (D).zeroGroup → H) :=
    ((D).fullSliceEquiv htop).toHomeomorph.measurableEmbedding
  have hmap : MeasurePreserving (Subtype.val : (D).zeroGroup → H) (R.componentSliceMeasure hz μ) mH := by
    refine ⟨hme.measurable, ?_⟩
    change (mH.comap (Subtype.val : (D).zeroGroup → H)).map Subtype.val = mH
    rw [hme.map_comap, Subtype.range_coe, htop, Subgroup.coe_top, Measure.restrict_univ]
  have hp : φ ∘ e = F := funext fun g => congrArg F (e.symm_apply_apply g)
  have hi' : Integrable φ m := (hm.integrable_comp_emb he).mp (hp.symm ▸ hi)
  refine ⟨(hmap.integrable_comp_emb hme (g := fun x : H => φ x)).mpr
    ((integrableOn_iff_comap_subtypeVal hH).mp hi'.integrableOn), ?_⟩
  calc
    _ = ∫ g, φ g ∂m := by
      rw [← hm.integral_comp he φ]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => (congrFun hp x).symm)
    _ = ∫ g in (H : Set G), φ g ∂m :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => h0 (e.symm g) hg).symm
    _ = ∫ g : H, φ g ∂mH := (integral_subtype_comap hH φ).symm
    _ = _ := (hmap.integral_comp hme (fun x : H => φ x)).symm

include ht in
set_option maxHeartbeats 800000 in
/-- Extend component tests by zero. Both the trace integral and the vector-valued
integral defining the same operator restrict to the component slice. -/
theorem regularCharacter_component {χ : R.splitComponent →* ℂˣ}
    (hΘ : IsRegularCharacterFunction π χ μ Θ) :
    IsRegularCharacterFunction (π.pullbackAlong (Subgroup.subtype H) continuous_subtype_val)
      (1 : (D).splitComponent →* ℂˣ) (R.componentSliceMeasure hz μ) (Θ ∘ componentPoint hz) := by
  let := R.t2Space
  have hs := R.lieSplitComponent_eq_bot_of_isCompactCartan ht
  have hz' := R.component_zeroGroup_top_of_lieSplitComponent_eq_bot hs
  have hs' := (D).lieSplitComponent_eq_bot_of_isCompactCartan
    (R.isCompactCartan_identityComponentCartanSubalgebra ht)
  have hf {b : H → ℂ} (hb : b ∈ TestFunction D 1) :
      extendIdentityComponentByZero b ∈ TestFunction R χ := by
    have hb' := ((D).mem_testFunction_of_fullSlice hz' hs').mp hb
    exact (R.mem_testFunction_of_fullSlice hz hs).mpr
      ⟨R.contMDiff_extendIdentityComponentByZero hb'.1, hasCompactSupport_extendIdentityComponentByZero hb'.2⟩
  have hrestrict {b : H → ℂ} (hb : b ∈ TestFunction D 1) :=
    component_integral hz ht _ (hΘ.2.1 _ (hf hb)) (fun g hg => by
      rw [extendIdentityComponentByZero_of_notMem _ hg, zero_mul])
  refine ⟨hΘ.1.comp ((R.fullSliceEquiv hz).symm.continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)).continuousOn
      (fun x hx => (regular_componentPoint_iff hz x).mpr hx), fun b hb => ?_, fun b hb => ?_⟩
  · simpa only [Function.comp_def, componentPoint, coe_fullSliceEquiv_symm,
      extendIdentityComponentByZero_coe] using (hrestrict hb).1
  obtain ⟨T,hT,htr,hop⟩ := hΘ.2.2 _ (hf hb)
  refine ⟨T,hT,?_,fun x => ?_⟩
  · simpa only [Function.comp_def, componentPoint, coe_fullSliceEquiv_symm,
      extendIdentityComponentByZero_coe] using! htr.trans (hrestrict hb).2
  have hi := component_integral hz ht _ (hop x).1 (fun g hg => by
    rw [extendIdentityComponentByZero_of_notMem _ hg, zero_smul])
  simpa only [Function.comp_def, componentPoint, coe_fullSliceEquiv_symm,
    extendIdentityComponentByZero_coe] using! And.intro hi.1 ((hop x).2.trans hi.2)

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
