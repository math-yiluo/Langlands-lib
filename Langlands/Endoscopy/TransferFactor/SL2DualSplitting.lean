import Langlands.Endoscopy.TransferFactor.SL2DualRoots
import Langlands.Endoscopy.TransferFactor.SL2Pairing

/-! # Normalized dual splittings for the SL₂ comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.TransferFactor.SL2

open Data.SL2EllipticTorus Parameter Multiplicative

/-- The scale for which the Tits representative is `weyl` in the basis `(e,h,2f)`. -/
def dualScale : ℂ :=
  (IsAlgClosed.exists_pow_nat_eq (1 / 2 : ℂ) (by decide : 0 < 2)).choose

theorem dualScale_sq : dualScale ^ 2 = 1 / 2 :=
  (IsAlgClosed.exists_pow_nat_eq (1 / 2 : ℂ) (by decide : 0 < 2)).choose_spec

theorem dualScale_ne : dualScale ≠ 0 := by
  intro h
  have e := dualScale_sq
  rw [h] at e
  norm_num at e

abbrev pinnedRoots := dualRoot dualScale

variable (W : Type) [Group W]

theorem ambientSplitting :
    IsDualSplitting (lgroup W).untwisted.group ambientPairing ambientBase j pinnedRoots 1 where
  torus_mem t := ⟨torus_mem _, Subgroup.mem_top _⟩
  injective := j_injective
  centralizer_le _ hg := j_centralizer hg.1
  roots_eq n hn := by
    constructor
    · rintro ⟨u, hu, h⟩
      rcases dualRoot_weight hn hu h with rfl | rfl
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨pinnedRoots i, ?_, dualRoot_hom _ i⟩
      intro h
      have hi := dualRoot_injective dualScale_ne i
      rw [show dualRoot dualScale i = 1 from h] at hi
      exact one_ne_zero (α := ℂ) (congrArg toAdd (hi (a₁ := ofAdd 1) (a₂ := ofAdd 0) rfl))
  root_hom i _ := dualRoot_hom _ i
  root_injective i _ := dualRoot_injective dualScale_ne i
  section_mem _ := ⟨dualGroup.one_mem, Subgroup.mem_top _⟩
  section_mul _ _ := by simp
  section_torus _ t := ⟨t, by simp⟩
  section_root _ i hi := ⟨i, hi, by simp⟩

variable {W} (H : Subgroup W) (hH : H.index = 2)

theorem toralSplitting :
    IsDualSplitting (endoscopicGroup H hH) toralPairing toralBase j xH (weylHom H hH) where
  torus_mem t := by
    rw [mem_endoscopicGroup]
    simp only [map_one, inv_one, mul_one, ← j_range]
    exact ⟨t, rfl⟩
  injective := j_injective
  centralizer_le g hg _ := by
    rw [mem_endoscopicGroup] at hg
    simpa only [map_one, inv_one, mul_one, j_range] using hg
  roots_eq n hn := by
    constructor
    · rintro ⟨u, hu, h⟩
      refine False.elim (hu (eq_one_of_toral hn h ?_))
      intro c
      have hm := h.1 c
      rw [mem_endoscopicGroup] at hm
      simpa only [map_one, inv_one, mul_one] using hm
    · rintro ⟨i, _⟩
      exact i.elim
  root_hom i := i.elim
  root_injective i := i.elim
  section_mem w := by
    rw [mem_endoscopicGroup]
    change weylHom H hH w * (weylHom H hH w)⁻¹ ∈ torusGroup
    rw [mul_inv_cancel]
    exact torusGroup.one_mem
  section_mul := map_mul _
  section_torus w t := by
    obtain ⟨a, ha⟩ := weylHom_conj_torus H hH w (t (ofAdd 1))
    exact ⟨_, ha.trans (j_powers a).symm⟩
  section_root _ i := i.elim

theorem pinnedRoots_product :
    pinnedRoots true (ofAdd 1) * pinnedRoots false (ofAdd (-1)) * pinnedRoots true (ofAdd 1) =
      weyl := by
  have h : (2 * dualScale)⁻¹ = dualScale := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_assoc, ← sq, dualScale_sq]
    norm_num
  apply Units.ext
  change upperMatrix (dualScale * 1) * lowerMatrix (dualScale * -1) *
    upperMatrix (dualScale * 1) = weylMatrix
  rw [mul_one, mul_neg_one, weylMatrix_eq, ← dualScale_sq,
    ← upper_lower_upper dualScale dualScale_ne, h]

variable (W)

theorem pinnedSimple :
    IsDualSimpleTitsElement (lgroup W).untwisted.group ambientPairing j pinnedRoots true weyl := by
  refine ⟨pinnedRoots false, dualRoot_hom _ false, pinnedRoots_product.symm, ?_⟩
  intro t
  change weyl * torus (t (ofAdd 1)) * weyl⁻¹ =
    torus (t (ofAdd (ambientPairing.coreflection true 1)))
  rw [weyl_conj_torus, ambientPairing_coreflection]
  exact congrArg torus (map_inv t (ofAdd 1)).symm

theorem pinnedTits :
    IsDualTitsElement (lgroup W).untwisted.group ambientPairing ambientBase j pinnedRoots
      (RootPairing.weylGroup.ofIdx ambientPairing true) weyl := by
  refine ⟨[⟨true, Finset.mem_singleton_self _⟩], [weyl], by simp, ?_,
    .cons (pinnedSimple W) .nil, by simp⟩
  rintro (_ | ⟨i, l⟩) he
  · have h := congrArg (fun w : ambientPairing.weylGroup => w.val.toHom.coweightMap 1) he
    change (1 : ℤ) = ambientPairing.coreflection true 1 at h
    rw [ambientPairing_coreflection] at h
    omega
  · simp

end Langlands.Endoscopy.TransferFactor.SL2
