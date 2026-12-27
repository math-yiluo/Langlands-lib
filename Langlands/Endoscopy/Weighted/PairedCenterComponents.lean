import Langlands.Endoscopy.Weighted.PairedInterval
import Langlands.Endoscopy.Weighted.DualNeutralAnnihilatorProof

/-! # Components of fixed centers and the projected relation lattices -/

namespace Langlands.Endoscopy.Weighted.CenterPresentation
open Nonstandard

noncomputable section
variable {ι X W : Type*} [PartialOrder ι] [OrderBot ι] [AddCommGroup X] [AddCommGroup W]
  (P : CenterPresentation ι X W)

/-- Image of the saturation in the original character lattice. -/
def saturatedImage (L : ι) : AddSubgroup W := (latticeSaturation (P.relations L)).map P.q

/-- Component order computed by the saturated equations. -/
def components (L : ι) : ℕ :=
  (latticeAnnihilator (latticeSaturation (P.relations L))).relIndex (P.center L)

theorem components_eq_neutral {D : BasedDatum} (Q : CenterPresentation ι D.Y W) (L : ι) :
    Q.components L = (dualNeutral D (Q.center L)).relIndex (Q.center L) := by
  rw [components, center, dualNeutral_latticeAnnihilator]

theorem lattice_le_saturatedImage (L : ι) : P.lattice L ≤ P.saturatedImage L :=
  AddSubgroup.map_mono (le_latticeSaturation _)

variable [Module.Free ℤ X] [Module.Finite ℤ X]

theorem components_eq (L : ι) : P.components L =
    (P.relations L).relIndex (latticeSaturation (P.relations L)) := by
  obtain ⟨_, _, _, hi, hj⟩ := annihilatorQuotient X _ _ (le_latticeSaturation (P.relations L))
    (isFiniteRelIndex_latticeSaturation _)
  exact hi.trans hj

theorem components_ne_zero (L : ι) : P.components L ≠ 0 := by
  rw [P.components_eq]
  exact (isFiniteRelIndex_latticeSaturation _).relIndex_ne_zero

variable [Module ℚ W]

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
theorem ker_inf_saturation (L : ι) : P.q.ker ⊓ latticeSaturation (P.relations L) =
    latticeSaturation (P.relations ⊥) := by
  apply le_antisymm
  · rintro x ⟨hx, n, hn, h⟩
    exact ⟨n, hn, P.faithful L ⟨P.q.ker.nsmul_mem hx n, h⟩⟩
  · rintro x ⟨n, hn, h⟩
    have he : P.q (n • x) = 0 := P.base h
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_eq_zero] at he
    exact ⟨he.resolve_left (Nat.cast_ne_zero.mpr hn.ne'), n, hn, P.mono bot_le h⟩

/-- The defect of saturation after projection is the ratio of the component
orders at the two ends of the interval. -/
theorem components_mul_index (L : ι) :
    P.components ⊥ * (P.lattice L).relIndex (P.saturatedImage L) = P.components L := by
  let A := P.relations L
  let B := latticeSaturation A
  let C := latticeSaturation (P.relations ⊥)
  have ha : A ≤ B := le_latticeSaturation _
  have hc : C ≤ B := by rw [show C = _ from (P.ker_inf_saturation L).symm]; exact inf_le_right
  have hi : A ⊓ C = P.relations ⊥ := by
    refine le_antisymm ?_ (le_inf (P.mono bot_le) (le_latticeSaturation _))
    rw [show C = _ from (P.ker_inf_saturation L).symm]
    exact (le_inf (inf_le_right.trans inf_le_left) inf_le_left).trans (P.faithful L)
  have he : B ⊔ (A ⊔ P.q.ker) = B ⊔ P.q.ker := by
    rw [← sup_assoc, sup_eq_left.mpr ha]
  rw [P.components_eq, P.components_eq, lattice, saturatedImage, AddSubgroup.relIndex_map_map]
  change (P.relations ⊥).relIndex C * (A ⊔ P.q.ker).relIndex (B ⊔ P.q.ker) = A.relIndex B
  rw [← he, AddSubgroup.relIndex_sup_right, ← AddSubgroup.inf_relIndex_right (A ⊔ P.q.ker) B,
    sup_inf_assoc_of_le _ ha, P.ker_inf_saturation L]
  have haC : A.relIndex (A ⊔ C) = (P.relations ⊥).relIndex C := by
    rw [AddSubgroup.relIndex_sup_left, ← AddSubgroup.inf_relIndex_right A C, hi]
  rw [← haC]
  exact AddSubgroup.relIndex_mul_relIndex _ _ _ le_sup_left (sup_le ha hc)

theorem index_ne_zero (L : ι) : (P.lattice L).relIndex (P.saturatedImage L) ≠ 0 :=
  right_ne_zero_of_mul (show P.components ⊥ * _ ≠ 0 by
    rw [P.components_mul_index]; exact P.components_ne_zero L)

/-- Measure both lattices relative to a common sublattice. -/
theorem common_index (L : ι) {K : AddSubgroup W} (hk : K ≤ P.lattice L) :
    K.relIndex (P.saturatedImage L) * P.components ⊥ = K.relIndex (P.lattice L) * P.components L := by
  rw [← P.components_mul_index L, ← AddSubgroup.relIndex_mul_relIndex _ _ _ hk
    (P.lattice_le_saturatedImage L), mul_assoc, mul_comm _ (P.components ⊥)]

end
end Langlands.Endoscopy.Weighted.CenterPresentation
