import Langlands.Endoscopy.Weighted.PairedCenterComponents
import Langlands.Endoscopy.Weighted.PairedConvolution

/-! # Cancellation of component orders and lattice factors for paired traces -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard RootInduction

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {ι X W : Type*} [PartialOrder ι] [OrderBot ι] [AddCommGroup X] [AddCommGroup W]

namespace CenterPresentation
variable (P : CenterPresentation ι X W)

/-- The reciprocal relative covolume in units of the common lattice, with
the component orders of the bottom and current centers. -/
def traceScale (K : AddSubgroup W) (L : ι) : ℂ :=
  (K.relIndex (P.saturatedImage L) : ℂ) * P.components ⊥ / P.components L

theorem traceScale_eq [Module.Free ℤ X] [Module.Finite ℤ X] [Module ℚ W] (L : ι)
    {K : AddSubgroup W} (hk : K ≤ P.lattice L) :
    P.traceScale K L = (K.relIndex (P.lattice L) : ℂ) := by
  apply (div_eq_iff (Nat.cast_ne_zero.mpr (P.components_ne_zero L))).mpr
  exact_mod_cast P.common_index L hk

end CenterPresentation

variable {Γ : Type*} [Group Γ] [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B}
  {ρ : CommonAction ψ Γ} {M : LeviPair ρ}

namespace PairedInterval
variable [OrderTop ι] (I : PairedInterval M ι)

/-- A single unit of covolume for both sides of the comparison. -/
def commonLattice (L : ι) : AddSubgroup (B.YQ ⧸ M.relations) :=
  I.first.lattice L ⊓ I.second.lattice L

theorem first_scale (L : ι) : I.first.traceScale (I.commonLattice L) L =
    ((I.second.lattice L).relIndex (I.first.lattice L) : ℂ) := by
  rw [commonLattice, I.first.traceScale_eq L inf_le_left, AddSubgroup.inf_relIndex_left]

theorem second_scale (L : ι) : I.second.traceScale (I.commonLattice L) L =
    ((I.first.lattice L).relIndex (I.second.lattice L) : ℂ) := by
  rw [commonLattice, I.second.traceScale_eq L inf_le_right, AddSubgroup.inf_relIndex_right]

theorem first_scale_ne_zero (L : ι) : I.first.traceScale (I.commonLattice L) L ≠ 0 := by
  rw [I.first_scale]
  exact Nat.cast_ne_zero.mpr (I.commensurable L).1.relIndex_ne_zero

theorem scale_ratio (L : ι) : I.second.traceScale (I.commonLattice L) L /
    I.first.traceScale (I.commonLattice L) L = (pairedScalar M (I.pair L) : ℂ) := by
  rw [I.second_scale, I.first_scale, ← I.index L, relativeIndex, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_natCast]

theorem ncard_roots (L : ι) : (I.cuts₂.face L).roots.val.ncard =
    (I.cuts₁.face L).roots.val.ncard := by
  change (I.pair L).second.ncard = (I.pair L).first.ncard
  rw [PairedCut.second]
  exact Set.ncard_preimage_of_injective_subset_range (PairedCut.index ψ).injective
    (fun i _ => (PairedCut.index ψ).surjective i)

/-- The trace calculation needs a common nonzero centralizer factor, but
neither of the stable orbital values needs to be nonzero. -/
theorem compare_traces (L : ι) {q : ℕ} (hq : q ≠ 0) (d : ℕ) {c : ℂ} (hc : c ≠ 0)
    {a b : ℂ} (h : c * (q : ℂ) ^ (d * (I.cuts₁.face L).roots.val.ncard) *
      I.first.traceScale (I.commonLattice L) L * a =
      c * (q : ℂ) ^ (d * (I.cuts₂.face L).roots.val.ncard) *
      I.second.traceScale (I.commonLattice L) L * b) :
    a = (pairedScalar M (I.pair L) : ℂ) * b := by
  rw [I.ncard_roots, mul_assoc, mul_assoc _ (I.second.traceScale _ _) b] at h
  have he := mul_left_cancel₀ (mul_ne_zero hc (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq))) h
  rw [← I.scale_ratio, div_mul_eq_mul_div, eq_div_iff (I.first_scale_ne_zero L), mul_comm]
  exact he

end PairedInterval

namespace PairedCut.Table
variable (T : Table M) (hd : LeviDirections ρ.first M.first)
local notation "I" => interval M hd

/-- The two fine counts with the centralizer constant and the lattice
normalization separated. The common trace is allowed to vary with the Levi. -/
def FineCounts (q d : ℕ) (c f : hd.cut.Interval → ℂ) : Prop :=
  ∀ L, f L =
    c L * (q : ℂ) ^ (d * ((I).cuts₁.face L).roots.val.ncard) *
      (I).first.traceScale ((I).commonLattice L) L *
      (rootTower ρ.first M.first).stable T.left ((I).cuts₁.face L).roots ∧
    f L = c L * (q : ℂ) ^ (d * ((I).cuts₂.face L).roots.val.ncard) *
      (I).second.traceScale ((I).commonLattice L) L *
      (rootTower ρ.second M.second).stable T.right ((I).cuts₂.face L).roots

theorem matches_of_fineCounts {q d : ℕ} {c f : hd.cut.Interval → ℂ} (hq : q ≠ 0)
    (hc : ∀ L, c L ≠ 0) (h : T.FineCounts hd q d c f) :
    T.Matches hd := by
  intro L
  exact (I).compare_traces L hq d (hc L) ((h L).1.symm.trans (h L).2)

end PairedCut.Table
end Langlands.Endoscopy.Weighted
