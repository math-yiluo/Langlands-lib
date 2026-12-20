import Langlands.Endoscopy.Weighted.DualTorusPlacement

/-! # Fixed dual centres under a change of coroot subsystem -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open Nonstandard Multiplicative

/-- A complex character of `D.Y` trivial on the coroots is trivial on the
integral coroot lattice. -/
theorem dualCentre_corootSpan {D : BasedDatum.{0,0,0}} {κ : DualTorus D}
    (hκ : κ ∈ dualCentre D) {y : D.Y} (hy : y ∈ D.datum.corootSpan ℤ) :
    κ (ofAdd y) = 1 := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hκ i
  | zero => exact map_one κ
  | add x z _ _ hx hz => rw [ofAdd_add, map_mul, hx, hz, one_mul]
  | smul n x _ hx => rw [ofAdd_zsmul, map_zpow, hx, one_zpow]

/-- A point of the coroot annihilator takes equal values at two cocharacters
whose difference lies in the integral coroot lattice. -/
theorem dualCentre_eq_of_sub_mem {D : BasedDatum.{0,0,0}} {κ : DualTorus D}
    (hκ : κ ∈ dualCentre D) {y z : D.Y} (h : y - z ∈ D.datum.corootSpan ℤ) :
    κ (ofAdd y) = κ (ofAdd z) := by
  have h1 := dualCentre_corootSpan hκ h
  rw [ofAdd_sub, map_div, div_eq_one] at h1
  exact h1

/-- The fixed centre of `A` in the ambient coordinates lies in that of `B`
whenever the coroot data of `B` are carried into those of `A`. -/
theorem dualTorusPlacementStatement (D : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] :
    DualTorusPlacementStatement D Γ := by
  rintro A B ⟨u, hchar, hcoroot, hact⟩ κ hκ
  obtain ⟨l, ⟨hlc, hlf⟩, rfl⟩ := Subgroup.mem_map.mp hκ
  -- `l` is invariant also under the inverse action of `A`.
  have hinv : ∀ γ z, l (ofAdd ((A.action γ).val.coweightEquiv.symm z)) = l (ofAdd z) := by
    intro γ z
    have h := DFunLike.congr_fun (hlf γ) (ofAdd ((A.action γ).val.coweightEquiv.symm z))
    rw [dualAction_apply, LinearEquiv.apply_symm_apply] at h
    exact h.symm
  refine Subgroup.mem_map.mpr ⟨l.comp u.toAddMonoidHom.toMultiplicative, ⟨?_, ?_⟩, ?_⟩
  · intro b
    obtain ⟨i, hi⟩ := hcoroot b
    change l (ofAdd (u (B.datum.datum.coroot b))) = 1
    rw [← hi]
    exact hlc i
  · intro γ
    refine MonoidHom.ext fun y => ?_
    change l (ofAdd (u ((B.action γ).val.coweightEquiv (toAdd y)))) = l (ofAdd (u (toAdd y)))
    have h := hact γ ((B.action γ).val.coweightEquiv (toAdd y))
    rw [LinearEquiv.symm_apply_apply] at h
    rw [dualCentre_eq_of_sub_mem hlc h, hinv γ]
  · refine MonoidHom.ext fun y => ?_
    change l (ofAdd (u (B.placement.characters (toAdd y)))) =
      l (ofAdd (A.placement.characters (toAdd y)))
    rw [hchar]

end Langlands.Endoscopy.Weighted
