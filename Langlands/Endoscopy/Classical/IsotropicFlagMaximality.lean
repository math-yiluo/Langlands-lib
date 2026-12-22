import Langlands.Endoscopy.CoTempered.FlagMaximality
import Langlands.Endoscopy.Classical.UnitaryRationalComparison

/-! # Maximality of isotropic flag stabilizers for types B, C and unitary groups -/

noncomputable section
open scoped CategoryTheory.MonObj Classical Langlands.PadicField.CanonicalLocalField
namespace Langlands.Endoscopy
open CoTempered Aubert.General
universe u

namespace EvenOrthogonal.Cuts
variable {n : ℕ}

theorem indices_subset_iff (c d : Cuts n) : c.indices ⊆ d.indices ↔ c.ends ⊆ d.ends := by
  constructor
  · intro h k hk
    have hb := c.bounds _ hk
    obtain _ | k := k
    · omega
    exact h (show (⟨k, hb.2⟩ : Fin n) ∈ c.indices from hk)
  · exact fun h _ hi => h hi

theorem indices_injective : Function.Injective (indices (n := n)) := by
  rintro ⟨c, hc⟩ ⟨d, hd⟩ e
  have h : c = d := Finset.Subset.antisymm ((indices_subset_iff _ _).mp e.le)
    ((indices_subset_iff _ _).mp e.ge)
  subst d
  rfl

@[simp] theorem ofIndices_indices (c : Cuts n) : ofIndices c.indices = c :=
  indices_injective (indices_ofIndices _)

/-- A set of positive dimensions at most `n` in zero-based coordinates. -/
def equivIndices : Cuts n ≃ Set (Fin n) where
  toFun := indices
  invFun := ofIndices
  left_inv := ofIndices_indices
  right_inv := indices_ofIndices

@[simp] theorem indices_single (i : Fin n) : (single i).indices = {i} := by
  ext j
  simp [indices, single, Fin.val_inj]

theorem indices_singleton_iff (c : Cuts n) : (∃ i, c.indices = {i}) ↔ ∃ i, c = single i := by
  refine exists_congr fun i => ?_
  rw [← indices_single, indices_injective.eq_iff]

end EvenOrthogonal.Cuts
open EvenOrthogonal.Cuts

namespace SplitBC
open scoped PadicPoints
variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) (b : Family) {n : ℕ}
local notation "𝕂" => K.Carrier

theorem standardParabolic_le_iff (c d : EvenOrthogonal.Cuts n) :
    (standardParabolic (b := b) K c).P ≤ (standardParabolic (b := b) K d).P ↔
      d.ends ⊆ c.ends := by
  rw [← stabilizer_eq, ← stabilizer_eq,
    RationalRealization.StandardFlags.stabilizer_le_iff, indices_subset_iff]

theorem standardParabolic_maximal_iff (c : EvenOrthogonal.Cuts n) :
    Maximal (fun Q => Q ∈ (rationalSystem K b n).parabolic ∧ Q ≠ ⊤)
      (standardParabolic (b := b) K c).P ↔ ∃ i, c = single i := by
  rw [← stabilizer_eq]
  exact ((rationalFlags K b n).stabilizer_maximal_iff c.indices).trans (indices_singleton_iff c)

theorem conjugate_standardParabolic_maximal_iff (g : points b n 𝕂) (c : EvenOrthogonal.Cuts n) :
    Maximal (fun Q => Q ∈ (rationalSystem K b n).parabolic ∧ Q ≠ ⊤)
      (conjugateSubgroup g (standardParabolic (b := b) K c).P) ↔ ∃ i, c = single i := by
  rw [← stabilizer_eq]
  exact ((rationalFlags K b n).conjugate_stabilizer_maximal_iff g c.indices).trans
    (indices_singleton_iff c)

theorem rank_zero (P : Subgroup (points b 0 𝕂)) (hP : P ∈ (rationalSystem K b 0).parabolic) :
    P = ⊤ := (rationalFlags K b 0).parabolic_eq_top_of_isEmpty P hP
end SplitBC

namespace QuasiSplitUnitary
open scoped PadicPoints
variable {p : ℕ} [Fact p.Prime] (F E : PadicField.{u} p)
  [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
  [IsScalarTower (Padic p) F.Carrier E.Carrier] (b : SplitBC.Family) {n : ℕ}

theorem standardParabolic_le_iff (c d : EvenOrthogonal.Cuts n) :
    (standardParabolic F E b c).P ≤ (standardParabolic F E b d).P ↔ d.ends ⊆ c.ends := by
  rw [← stabilizer_eq, ← stabilizer_eq,
    RationalRealization.StandardFlags.stabilizer_le_iff, indices_subset_iff]

theorem standardParabolic_maximal_iff (c : EvenOrthogonal.Cuts n) :
    Maximal (fun Q => Q ∈ (parabolics F E b n).parabolic ∧ Q ≠ ⊤)
      (standardParabolic F E b c).P ↔ ∃ i, c = single i := by
  rw [← stabilizer_eq]
  exact ((standardFlags F E b n).stabilizer_maximal_iff c.indices).trans (indices_singleton_iff c)

theorem conjugate_standardParabolic_maximal_iff (g : points F E b n) (c : EvenOrthogonal.Cuts n) :
    Maximal (fun Q => Q ∈ (parabolics F E b n).parabolic ∧ Q ≠ ⊤)
      (conjugateSubgroup g (standardParabolic F E b c).P) ↔ ∃ i, c = single i := by
  rw [← stabilizer_eq]
  exact ((standardFlags F E b n).conjugate_stabilizer_maximal_iff g c.indices).trans
    (indices_singleton_iff c)
end QuasiSplitUnitary
end Langlands.Endoscopy
