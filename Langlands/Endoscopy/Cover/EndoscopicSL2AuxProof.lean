import Langlands.Endoscopy.Cover.EndoscopicSL2Aux

/-! # Construction of the twisted auxiliary embedding in matrix coordinates -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open Data.SL2EllipticTorus Parameter
open scoped Classical
attribute [local instance] auxiliaryTopology

variable {W : Type} [Group W] (U : Subgroup W) (hU : U.index = 2)

local notation "H" => endoscopicGroup U hU
local notation "n" => weylHom U hU
local notation "A" => inducedAction U hU

private theorem torus_inj : Function.Injective torus := by
  intro a b h
  exact Units.ext (congrArg (fun g : ComplexGL 3 => g.val 0 0) h)

private def coord (g : H) : ℂˣ :=
  (show ∃ t, torus t = g.val.1 * (n g.val.2)⁻¹ from g.property).choose

private theorem coord_eq (g : H) : torus (coord U hU g) = g.val.1 * (n g.val.2)⁻¹ :=
  (show ∃ t, torus t = g.val.1 * (n g.val.2)⁻¹ from g.property).choose_spec

private theorem coord_fst (g : H) : g.val.1 = torus (coord U hU g) * n g.val.2 := by
  rw [coord_eq, inv_mul_cancel_right]

private theorem coord_mul (g h : H) : dualHilbert (coord U hU (g * h)) =
    dualHilbert (coord U hU g) * A g.val.2 (dualHilbert (coord U hU h)) := by
  have he : coord U hU (g * h) = coord U hU g *
      (if g.val.2 ∈ U then coord U hU h else (coord U hU h)⁻¹) := by
    apply torus_inj
    rw [coord_eq, map_mul]
    change g.val.1 * h.val.1 * (n (g.val.2 * h.val.2))⁻¹ = _
    rw [map_mul, coord_fst U hU g, coord_fst U hU h]
    have hw : n g.val.2 * torus (coord U hU h) * (n g.val.2)⁻¹ =
        torus (if g.val.2 ∈ U then coord U hU h else (coord U hU h)⁻¹) := by
      rw [weylHom_apply]
      split_ifs
      · simp
      · exact weyl_conj_torus _
    rw [← hw]
    group
  rw [he, map_mul]
  by_cases hg : g.val.2 ∈ U <;> simp [hg, inducedAction, dualHilbert]

variable [TopologicalSpace W] [IsTopologicalGroup W] (ho : IsOpen (U : Set W))

include ho in
private theorem coord_cont : Continuous (coord U hU) := by
  have ht : Continuous (fun g : H => torus (coord U hU g)) := by
    simp_rw [coord_eq]
    exact continuous_subtype_val.fst.mul
      ((continuous_weylHom U hU ho).comp continuous_subtype_val.snd).inv
  exact Units.continuous_iff.mpr ⟨(Units.continuous_val.comp ht).matrix_elem 0 0,
    (Units.continuous_val.comp ht).matrix_elem 2 2⟩

variable (r : W → ℂˣ × ℂˣ) (hr : IsAuxiliaryCocycle U hU r)

include ho hr in
private theorem exists_embedding :
    ∃! j : H →ₜ* AuxiliaryLGroup U hU, IsAuxiliaryEmbedding U hU r j := by
  let j : H →ₜ* AuxiliaryLGroup U hU := {
    toFun g := ⟨dualHilbert (coord U hU g) * r g.val.2, g.val.2⟩
    map_one' := by
      have hc : coord U hU 1 = 1 := by apply torus_inj; rw [coord_eq]; simp
      change SemidirectProduct.mk (dualHilbert (coord U hU 1) * r 1) (1 : W) = _
      rw [hc, map_one, hr.2.1, mul_one]
      rfl
    map_mul' g h := by
      apply SemidirectProduct.ext
      · change dualHilbert (coord U hU (g * h)) * r (g.val.2 * h.val.2) =
          dualHilbert (coord U hU g) * r g.val.2 *
            A g.val.2 (dualHilbert (coord U hU h) * r h.val.2)
        rw [coord_mul, hr.2.2, map_mul]
        ac_rfl
      · rfl
    continuous_toFun := by
      have hc := coord_cont U hU ho
      have hw : Continuous (fun g : H => g.val.2) := continuous_subtype_val.snd
      exact continuous_induced_rng.mpr (((hc.prodMk hc.inv).mul (hr.1.comp hw)).prodMk hw) }
  refine ⟨j, ⟨?_, ?_⟩, ?_⟩
  · intro g h e
    have hw : g.val.2 = h.val.2 := congrArg SemidirectProduct.right e
    have he : coord U hU g * (r g.val.2).1 = coord U hU h * (r h.val.2).1 :=
      congrArg (fun x : AuxiliaryLGroup U hU => x.left.1) e
    rw [hw] at he
    refine Subtype.ext (Prod.ext ?_ hw)
    rw [coord_fst U hU g, coord_fst U hU h, mul_right_cancel he, hw]
  · intro g z hz
    have h : coord U hU g = z := by
      apply torus_inj
      rw [coord_eq, hz, mul_inv_cancel_right]
    rw [← h]
    rfl
  · intro k hk
    apply DFunLike.ext
    intro g
    exact hk.2 g _ (coord_fst U hU g)

omit [IsTopologicalGroup W] in
include hr in
private theorem restrict_inverse : ∃ ρ : U →ₜ* ℂˣ, (∀ u : U, ρ u = (r u.val).1⁻¹) ∧
    ∀ (a : ℂˣ × ℂˣ) (u : U), (a * r u.val * A u.val a⁻¹).1⁻¹ = ρ u := by
  let ρ : U →ₜ* ℂˣ := {
    toFun u := (r u.val).1⁻¹
    map_one' := by change (r 1).1⁻¹ = 1; rw [hr.2.1]; simp
    map_mul' u v := by
      change (r (u.val * v.val)).1⁻¹ = _
      rw [hr.2.2]
      simp [inducedAction, u.property, mul_comm]
    continuous_toFun := (hr.1.comp continuous_subtype_val).fst.inv }
  refine ⟨ρ, fun _ => rfl, ?_⟩
  intro a u
  change _ = (r u.val).1⁻¹
  simp [inducedAction, u.property]

theorem auxiliary : AuxiliaryStatement := by
  intro F E K _ _ _ _ _ _ _ _ _ h₂ τ W _ _ _ q hq U hU D
  constructor
  · exact ⟨continuous_const, rfl, fun w v => by simp⟩
  intro r hr
  exact ⟨exists_embedding U hU (weilStabilizer_isOpen τ q) r hr,
    restrict_inverse U hU r hr⟩

end Langlands.Endoscopy.Cover.EndoscopicSL2
