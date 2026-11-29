import Mathlib.Topology.Covering.Basic

/-! # Base change of a covering map -/

namespace Langlands

/-- The fibre product of a map to a space with a change of base. -/
abbrev CoveringFibreProduct {P G K : Type*} (p : P → K) (r : G → K) :=
  { x : P × G // p x.1 = r x.2 }

namespace CoveringFibreProduct

open Set Topology

variable {P G K : Type*} [TopologicalSpace P] [TopologicalSpace G]
  {p : P → K} {r : G → K}

/-- The projection of the fibre product to the new base. -/
def projection (x : CoveringFibreProduct p r) : G := x.val.2

@[fun_prop]
theorem continuous_projection : Continuous (projection (p := p) (r := r)) :=
  continuous_snd.comp continuous_subtype_val

variable [TopologicalSpace K]

/-- A continuous base change of a covering map is a covering map. -/
theorem isCoveringMap_projection (hp : IsCoveringMap p) (hr : Continuous r) :
    IsCoveringMap (projection (p := p) (r := r)) := by
  intro g
  obtain ⟨hF, U, hgU, hU, _, Q, hQ⟩ := hp (r g)
  let V := r ⁻¹' U
  let F := p ⁻¹' {r g}
  let q := projection (p := p) (r := r)
  have hV : IsOpen V := hU.preimage hr
  let enter (x : q ⁻¹' V) : p ⁻¹' U := ⟨x.val.val.1, by
    change p x.val.val.1 ∈ U
    rw [x.val.property]
    exact x.property⟩
  let toU (y : V) : U := ⟨r y.val, y.property⟩
  let back (y : V × F) : p ⁻¹' U := Q.symm (toU y.1, y.2)
  have hback (y : V × F) : p (back y).val = r y.1.val := by
    have he := hQ (back y)
    change (Q (Q.symm (toU y.1, y.2))).1.val = p (back y).val at he
    rw [Q.apply_symm_apply] at he
    exact he.symm
  let toV (x : q ⁻¹' V) : V := ⟨x.val.val.2, x.property⟩
  let lift (y : V × F) : CoveringFibreProduct p r := ⟨((back y).val, y.1.val), hback y⟩
  let chart : (q ⁻¹' V) ≃ₜ V × F :=
    { toFun := fun x => (toV x, (Q (enter x)).2)
      invFun := fun y => ⟨lift y, y.1.property⟩
      left_inv := by
        intro x
        have he : toU (toV x) = (Q (enter x)).1 :=
          Subtype.ext (x.val.property.symm.trans (hQ (enter x)).symm)
        have hb : back (toV x, (Q (enter x)).2) = enter x := by
          change Q.symm (toU (toV x), (Q (enter x)).2) = enter x
          rw [he, Prod.mk.eta, Q.symm_apply_apply]
        apply Subtype.ext
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        exact congrArg Subtype.val hb
      right_inv := by
        intro y
        have he : enter ⟨lift y, y.1.property⟩ = back y := Subtype.ext rfl
        apply Prod.ext
        · rfl
        · change (Q (enter ⟨lift y, y.1.property⟩)).2 = y.2
          rw [he]
          change (Q (Q.symm (toU y.1, y.2))).2 = y.2
          rw [Q.apply_symm_apply]
      continuous_toFun := by
        have hEnter : Continuous enter :=
          ((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _
        have hToV : Continuous toV := (continuous_projection.comp continuous_subtype_val).subtype_mk _
        exact hToV.prodMk (continuous_snd.comp (Q.continuous.comp hEnter))
      continuous_invFun := by
        have hToU : Continuous toU := (hr.comp continuous_subtype_val).subtype_mk _
        have hBack : Continuous back := Q.symm.continuous.comp ((hToU.comp continuous_fst).prodMk continuous_snd)
        have hLift : Continuous lift :=
          ((continuous_subtype_val.comp hBack).prodMk (continuous_subtype_val.comp continuous_fst)).subtype_mk _
        exact hLift.subtype_mk _ }
  exact (show IsEvenlyCovered q g F from
    ⟨hF, V, hgU, hV, hV.preimage continuous_projection, chart, fun _ => rfl⟩).to_isEvenlyCovered_preimage

end CoveringFibreProduct

end Langlands
