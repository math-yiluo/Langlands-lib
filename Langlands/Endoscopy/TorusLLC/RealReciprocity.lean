import Langlands.Endoscopy.TorusLLC.Reciprocity
import Langlands.Weil.RealAbelianizationProof

/-! # Reciprocity on the subgroups of the real Weil group -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open Weil.Archimedean Weil.Archimedean.RealWeil

local notation "Ω" => AlgebraicClosure ℝ
local notation "q" => MW.realWeilProjection

variable (E : IntermediateField ℝ Ω)

/-- The intermediate fields are the two endpoints of the quadratic extension. -/
theorem realSubextension_dichotomy : E = ⊥ ∨ E = ⊤ := by
  have hd : Module.finrank ℝ Ω = 2 := realClosureEquiv.toLinearEquiv.finrank_eq.symm.trans
    Complex.finrank_real_complex
  let : FiniteDimensional ℝ Ω := FiniteDimensional.of_finrank_pos (by rw [hd]; decide)
  exact (IntermediateField.isSimpleOrder_of_finrank_prime ℝ Ω
    (by rw [hd]; decide)).eq_bot_or_eq_top E

theorem ofComplex_mem_weilSubgroup (z : ℂˣ) : ofComplex z ∈ weilSubgroup q E := by
  change q (ofComplex z) ∈ E.fixingSubgroup
  rw [realWeilProjection_apply, toGalois_ofComplex, map_one]
  exact E.fixingSubgroup.one_mem

/-- Over the full closure, the complex coordinate identifies the Weil
subgroup with complex units, with inverse the identity-component inclusion. -/
def realTopWeilEquiv (h : E = ⊤) : weilSubgroup q E ≃ₜ* ℂˣ where
  toFun w := w.val.complexPart
  invFun z := ⟨ofComplex z, ofComplex_mem_weilSubgroup E z⟩
  left_inv w := Subtype.ext (RealWeil.ext rfl (parity_eq_false_of_mem_top E h w).symm)
  right_inv _ := rfl
  map_mul' w v := complexPart_mul_of_parity (parity_eq_false_of_mem_top E h w) v.val
  continuous_toFun := continuous_complexPart.comp continuous_subtype_val
  continuous_invFun := ofComplex.continuous.subtype_mk _

private theorem mem_weilSubgroup_of_bot (h : E = ⊥) (w : RealWeil) :
    w ∈ weilSubgroup q E := by
  change q w ∈ E.fixingSubgroup
  rw [h, IntermediateField.fixingSubgroup_bot]
  exact Subgroup.mem_top _

/-- The base field imposes no restriction on Weil elements. -/
def realBottomWeilEquiv (h : E = ⊥) : weilSubgroup q E ≃ₜ* RealWeil where
  toFun := Subtype.val
  invFun w := ⟨w, mem_weilSubgroup_of_bot E h w⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

theorem realBottomReciprocity_kernel (h : E = ⊥) :
    (realBottomReciprocity E).ker = (commutator (weilSubgroup q E)).topologicalClosure := by
  let e := realBottomWeilEquiv E h
  have hk : (realBottomReciprocity E).ker =
      (abelianCoordinate.toMonoidHom.comp e.toMonoidHom).ker := by
    ext w
    change Units.map (algebraMap ℝ E : ℝ →* E) (abelianCoordinate w.val) = 1 ↔
      abelianCoordinate w.val = 1
    exact (Units.map_injective (f := (algebraMap ℝ E : ℝ →* E))
      (algebraMap ℝ E).injective).eq_iff' (map_one _)
  rw [hk]
  refine le_antisymm ?_ (Subgroup.topologicalClosure_minimal _
    (Abelianization.commutator_subset_ker _) ?_)
  · intro w hw
    obtain ⟨y, hy⟩ := exists_commutator_j (e w) hw
    apply Subgroup.le_topologicalClosure
    rw [commutator_eq_closure]
    apply Subgroup.subset_closure
    refine ⟨e.symm (ofComplex y), e.symm j, ?_⟩
    apply e.injective
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv,
      e.apply_symm_apply, e.apply_symm_apply, ← commutatorElement_def, ← hy]
  · exact isClosed_eq (abelianCoordinate.continuous.comp e.continuous) continuous_const

theorem realTopReciprocity_bijective (h : E = ⊤) :
    Function.Bijective (realTopReciprocity E h) := by
  let a := realClosureEquiv.trans ((IntermediateField.equivOfEq h).trans
    IntermediateField.topEquiv).symm
  exact (Units.map_bijective (f := a.toMonoidHom) a.bijective).comp
    (realTopWeilEquiv E h).bijective

theorem realReciprocity_abelianization :
    IsWeilReciprocity q realReciprocity := by
  intro E _
  let : TopologicalSpace E := moduleTopology ℝ E
  let : IsModuleTopology ℝ E := ⟨rfl⟩
  by_cases h : E = ⊤
  · simp only [realReciprocity, dite_eq_left h]
    have hb := realTopReciprocity_bijective E h
    refine ⟨?_, hb.surjective, ?_⟩
    · let a := realClosureEquiv.trans ((IntermediateField.equivOfEq h).trans
        IntermediateField.topEquiv).symm
      let : IsModuleTopology ℝ ℂ := by
        apply isModuleTopologyOfFiniteDimensional
      let : ContinuousAdd E := IsModuleTopology.toContinuousAdd ℝ E
      have hc : Continuous a := IsModuleTopology.continuous_of_linearMap a.toLinearMap
      exact (Units.continuous_map (f := a.toMonoidHom) hc).comp (realTopWeilEquiv E h).continuous
    · have hk := MonoidHom.ker_eq_bot _ hb.injective
      have hm : commutator (weilSubgroup q E) = ⊥ :=
        bot_unique ((Abelianization.commutator_subset_ker _).trans hk.le)
      rw [hm, hk]
      apply SetLike.coe_injective
      let : T2Space (weilSubgroup q E) := (realTopWeilEquiv E h).toHomeomorph.symm.t2Space
      rw [Subgroup.coe_topologicalClosure_bot, isClosed_singleton.closure_eq]
      rfl
  · have h₀ := (realSubextension_dichotomy E).resolve_right h
    simp only [realReciprocity, dite_eq_right h]
    refine ⟨?_, ?_, realBottomReciprocity_kernel E h₀⟩
    · have hc : Continuous (algebraMap ℝ E) := continuous_algebraMap ℝ E
      exact (Units.continuous_map (f := (algebraMap ℝ E : ℝ →* E)) hc).comp
        (abelianCoordinate.continuous.comp continuous_subtype_val)
    · have hb : Function.Bijective (algebraMap ℝ E) := by
        subst E
        exact (IntermediateField.botEquiv ℝ Ω).symm.bijective
      exact (Units.map_bijective (f := (algebraMap ℝ E : ℝ →* E)) hb).surjective.comp
        (abelianCoordinate_surjective.comp (realBottomWeilEquiv E h₀).surjective)

end Langlands.Endoscopy.TorusLLC
