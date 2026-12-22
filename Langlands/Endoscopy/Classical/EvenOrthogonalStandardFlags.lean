import Langlands.Endoscopy.Classical.EvenOrthogonalDynamicModel
import Langlands.Endoscopy.Classical.OddOrthogonalDynamicModel
import Langlands.Endoscopy.Classical.EvenOrthogonalFlagProof
import Langlands.GroupScheme.Rational.PointContainmentFromDensity

/-! # Simultaneous standardness of the even special orthogonal flags -/

noncomputable section
set_option maxHeartbeats 1400000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel
open GroupScheme GroupScheme.GeneralLinear OuterDiagonal SelfDualBlocks
open Aubert.General.RepresentedParabolic
universe u
variable {F : Type u} [Field F] [CharZero F] {m r : ℕ} {d : Fˣ}
local notation "N" => SplitBC.size SplitBC.Family.sp (m + 1)
local notation "R" => CommRingCat.of F

namespace Frame
variable (b : Frame m d r)

/-- The generic cocharacter of the adapted torus in the group scheme. -/
def genericHom := CommGroupScheme.groupHom (weight N r F (exponent N r) b.room) ≫ b.torus

theorem generic_rep : b.genericHom ≫ b.rep = diagonalCocharacter (Coord m) R (exponent N r) :=
  b.weight_rep _ (exponent_rev N r) (exponent_middle N r)
end Frame

private theorem exponent_lt {i j : Coord m} (h : j < i)
    (he : ¬ (r ≤ i.val ∧ r ≤ i.rev.val ∧ r ≤ j.val ∧ r ≤ j.rev.val)) :
    exponent N r i < exponent N r j := by
  have hv : j.val < i.val := h
  have hrev : i.rev.val < j.rev.val := by
    rw [Fin.val_rev, Fin.val_rev]
    omega
  unfold exponent
  omega

/-- Standardness for the frame afforded by the flag itself. -/
theorem flagFrame_standard (s : StandardFlag m d) :
    Dynamic.parabolic (flagFrame s).genericHom ≤ Dynamic.parabolic (flagHom s) := by
  let b := flagFrame s
  rw [Dynamic.parabolic_eq_comap_of_isClosedSubgroup b.genericHom b.rep b.closed_rep,
      Dynamic.parabolic_eq_comap_of_isClosedSubgroup (flagHom s) b.rep b.closed_rep,
      Frame.generic_rep, flag_rep]
  apply SubgroupFunctor.comap_mono
  apply diagonal_parabolic_le
  intro i j h
  have hij : flagLabel s j < flagLabel s i := neg_lt_neg_iff.mp h
  apply exponent_lt (lt_of_not_ge fun hle =>
    (not_lt_of_ge (SplitBC.cutLabel_monotone (b := .sp) (cells s) hle)) hij)
  rintro ⟨h₁,h₂,h₃,h₄⟩
  rw [flagLabel_middle s i h₁ h₂, flagLabel_middle s j h₃ h₄] at hij
  exact lt_irrefl _ hij

/-- Every positive dimension in the common chain of hyperbolic pairs. -/
def allCuts (m : ℕ) : Cuts m where
  ends := Finset.Icc 1 m
  bounds _ h := Finset.mem_Icc.mp h

open EpsilonHermitianForm in
theorem common_chain_le (s : StandardFlag m d) (z : Option {z : F // z ^ 2 = d.val}) :
    (⟨allCuts m, z⟩ : StandardFlag m d).connectedP ≤ s.connectedP := by
  intro g hg
  simp only [StandardFlag.connectedP, Subgroup.mem_inf, Subgroup.mem_iInf] at hg ⊢
  have hflag (k : ℕ) (hk : k ≤ m) : g ∈ (form m d).siegelParabolic (flag m F k) := by
    by_cases h : 0 < k
    · exact hg.2 _ (Or.inl ⟨k, Finset.mem_Icc.mpr ⟨h, hk⟩, rfl⟩)
    · have e : flag m F k = ⊥ := by
        rw [show k = 0 by omega]
        simp [flag]
      rw [e, mem_siegelParabolic_iff, Submodule.map_bot]
  refine ⟨hg.1, ?_⟩
  rintro _ (⟨k,hk,rfl⟩ | ⟨w,_,rfl⟩)
  · exact hflag k (s.cuts.bounds k hk).2
  · exact stabilizes_completion hg.1 (hflag m le_rfl) w.property

open scoped Langlands.PadicField.CanonicalLocalField
attribute [local instance] SplitBC.padic_charZero
variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) {d₀ : K.Carrierˣ}
local notation "𝕂" => K.Carrier

theorem parabolic_le_of_flags {s t : StandardFlag m d₀} (h : s.connectedP ≤ t.connectedP) :
    Dynamic.parabolic (flagHom s) ≤ Dynamic.parabolic (flagHom t) := by
  have hle : (standardParabolic K s).P ≤ (standardParabolic K t).P := by
    rw [standardParabolic_P, standardParabolic_P]
    exact Subgroup.map_mono (fun _ hx => h hx)
  have red := reductive m d₀
  obtain ⟨A, _, _, a, _, _, ha, _, _, _, he, _, _⟩ := exists_dynamicParabolicDatum red (flagHom s)
  obtain ⟨B, _, _, b, _, _, hb, _, _, _, hf, _, _⟩ := exists_dynamicParabolicDatum red (flagHom t)
  have := ha.isClosedSubgroup.isAffineHom
  have := ha.smooth
  have := red.smooth
  have := red.connectedSpace
  have := ha.connectedSpace
  rw [← he, ← hf]
  apply SubgroupFunctor.range_le_of_localField_points hb.isClosedSubgroup
  rw [he, hf]
  intro y hy
  exact (flag_membership K t y).1.mpr (hle ((flag_membership K s y).1.mp hy))

/-- The binary frame orders the common chain. -/
theorem binary_standard (s : StandardFlag m d₀) :
    Dynamic.parabolic (Frame.binary m d₀).genericHom ≤ Dynamic.parabolic (flagHom s) :=
  (flagFrame_standard (⟨allCuts m, none⟩ : StandardFlag m d₀)).trans
    (parabolic_le_of_flags K (common_chain_le s none))

/-- A single split frame makes every flag standard, including the other completion. -/
theorem wing_standard (z : {z : 𝕂 // z ^ 2 = d₀.val}) (s : StandardFlag m d₀) :
    Dynamic.parabolic (Frame.wing m z).genericHom ≤ Dynamic.parabolic (flagHom s) :=
  (flagFrame_standard (⟨allCuts m, some z⟩ : StandardFlag m d₀)).trans
    (parabolic_le_of_flags K (common_chain_le s (some z)))

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
