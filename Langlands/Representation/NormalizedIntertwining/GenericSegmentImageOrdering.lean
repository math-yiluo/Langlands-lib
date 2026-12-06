import Langlands.Representation.NormalizedIntertwining.RefinedIntertwiningAtPoint
import Langlands.Representation.NormalizedIntertwining.SegmentDiagram
import Langlands.Representation.CuspidalSupport.MinimalJacquetProof

/-!
# Ordering the factors of a refined segment

The refinement of a segment of repeated generic blocks lists the factors
of each copy consecutively. Transposition collects the repeated factors
into segments and relates their reversals to the original reversal.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear

variable {m k : ℕ}

/-- Number the pairs `(copy, factor)` with the copies consecutive, using the same index
type as the numbering in which each factor occupies a consecutive segment. -/
def copyPosition (m k : ℕ) :
    (Σ _ : Fin (k + 1), Fin m) ≃ Fin (∑ _ : Fin m, (k + 1)) :=
  finSigmaFinEquiv.trans (finCongr (by simp [Nat.mul_comm]))

/-- Move from the order of the repeated products to the order of consecutive segments. -/
def segmentTranspose (m k : ℕ) : Equiv.Perm (Fin (∑ _ : Fin m, (k + 1))) :=
  (copyPosition m k).symm.trans
    (({ toFun := fun x => ⟨x.2, x.1⟩
        invFun := fun x => ⟨x.2, x.1⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl } :
      (Σ _ : Fin (k + 1), Fin m) ≃ (Σ _ : Fin m, Fin (k + 1))).trans
      (segmentPosition (fun _ : Fin m => k)))

@[simp]
theorem segmentTranspose_copyPosition (c : Fin (k + 1)) (l : Fin m) :
    segmentTranspose m k (copyPosition m k ⟨c, l⟩) =
      segmentPosition (fun _ : Fin m => k) ⟨l, c⟩ := by
  simp [segmentTranspose]

@[simp]
theorem segmentTranspose_symm_segmentPosition (c : Fin (k + 1)) (l : Fin m) :
    (segmentTranspose m k).symm (segmentPosition (fun _ : Fin m => k) ⟨l, c⟩) =
      copyPosition m k ⟨c, l⟩ :=
  (segmentTranspose m k).symm_apply_eq.mpr (segmentTranspose_copyPosition c l).symm

theorem copyPosition_lt_iff (x y : Σ _ : Fin (k + 1), Fin m) :
    copyPosition m k x < copyPosition m k y ↔
      x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.val < y.2.val) := by
  change ((finSigmaFinEquiv x : Fin (∑ _ : Fin (k + 1), m)) : ℕ) <
    ((finSigmaFinEquiv y : Fin (∑ _ : Fin (k + 1), m)) : ℕ) ↔ _
  exact BlockShape.finSigmaFinEquiv_lt_iff x y

/-- Returning to copy order is increasing within each factor's segment. -/
theorem segmentTranspose_symm_increasing (l : Fin m) {c d : Fin (k + 1)} (h : c < d) :
    (segmentTranspose m k).symm (segmentPosition (fun _ : Fin m => k) ⟨l, c⟩) <
      (segmentTranspose m k).symm (segmentPosition (fun _ : Fin m => k) ⟨l, d⟩) := by
  simp only [segmentTranspose_symm_segmentPosition, copyPosition_lt_iff]
  exact Or.inl h

@[simp]
theorem segmentReversal_segmentPosition (c : Fin (k + 1)) (l : Fin m) :
    segmentReversal (fun _ : Fin m => k)
      (segmentPosition (fun _ : Fin m => k) ⟨l, c⟩) =
      segmentPosition (fun _ : Fin m => k) ⟨l, Fin.revPerm c⟩ := by
  simp [segmentReversal]

theorem segmentTranspose_conjugate_apply (c : Fin (k + 1)) (l : Fin m) :
    ((segmentTranspose m k)⁻¹ * segmentReversal (fun _ : Fin m => k) *
        segmentTranspose m k) (copyPosition m k ⟨c, l⟩) =
      copyPosition m k ⟨Fin.revPerm c, l⟩ := by
  simp [Equiv.Perm.mul_apply]

section Uniform

set_option backward.isDefEq.respectTransparency false

variable {r : ℕ} (C : BlockShape r) (hr : 0 < r)

local notation "B" => BlockShape.uniform (k + 1) r hr
local notation "S" => (fun _ : Fin (k + 1) => C)

theorem repeatedFlatten_length :
    ((B).flatten S).length = ∑ _ : Fin C.length, (k + 1) := by
  change ∑ _ : Fin (k + 1), C.length = ∑ _ : Fin C.length, (k + 1)
  simp [Nat.mul_comm]

theorem cast_flattenBlockEquiv_repeated (c : Fin (k + 1)) (l : Fin C.length) :
    Fin.cast (repeatedFlatten_length (k := k) C hr) ((B).flattenBlockEquiv S ⟨c, l⟩) =
      copyPosition C.length k ⟨c, l⟩ := rfl

theorem refinedPermutation_uniform_apply (σ : Equiv.Perm (Fin (k + 1)))
    (c : Fin (k + 1)) (l : Fin C.length) :
    refinedPermutation B S σ ((B).flattenBlockEquiv S ⟨c, l⟩) =
      (B).flattenBlockEquiv S ⟨σ c, l⟩ := by
  unfold refinedPermutation
  have h : (Equiv.sigmaCongrLeft
      (β := fun _ : Fin (k + 1) => Fin C.length) σ.symm).symm ⟨c, l⟩ = ⟨σ c, l⟩ := by
    apply (Equiv.sigmaCongrLeft (β := fun _ : Fin (k + 1) => Fin C.length) σ.symm).injective
    simp [Equiv.sigmaCongrLeft]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, finCongr_apply]
  exact (congrArg (fun x : Σ _ : Fin (k + 1), Fin C.length =>
    Fin.cast (show ((permutedShape B σ).flatten S).length = ((B).flatten S).length from rfl)
      ((permutedShape B σ).flattenBlockEquiv S x)) h).trans (Fin.ext rfl)

theorem segmentTranspose_conjugate (j : Fin ((B).flatten S).length) :
    let e := Fin.cast (repeatedFlatten_length (k := k) C hr)
    let w' := segmentTranspose C.length k
    let w := segmentReversal (fun _ : Fin C.length => k)
    (w'⁻¹ * w * w') (e j) = e (refinedPermutation B S Fin.revPerm j) := by
  obtain ⟨⟨c, l⟩, rfl⟩ := ((B).flattenBlockEquiv S).surjective j
  dsimp only
  rw [refinedPermutation_uniform_apply, cast_flattenBlockEquiv_repeated,
    cast_flattenBlockEquiv_repeated]
  exact segmentTranspose_conjugate_apply c l

/-- The bound on the real shifts makes every factor in an earlier copy precede every
factor in a later copy in the decreasing real order. Within each copy use `Antitone v`. -/
theorem antitone_copyExponents (a : ℝ) (v : Fin C.length → ℝ)
    (hv : Antitone v) (hvabs : ∀ l, |v l| < 1 / 2) :
    Antitone (fun j : Fin ((B).flatten S).length =>
      let x := ((B).flattenBlockEquiv S).symm j
      a + k - (x.1 : ℕ) + v x.2) := by
  intro i j hij
  obtain ⟨⟨c, l⟩, rfl⟩ := ((B).flattenBlockEquiv S).surjective i
  obtain ⟨⟨d, h⟩, rfl⟩ := ((B).flattenBlockEquiv S).surjective j
  dsimp only
  rw [((B).flattenBlockEquiv S).symm_apply_apply ⟨c, l⟩,
    ((B).flattenBlockEquiv S).symm_apply_apply ⟨d, h⟩]
  rcases lt_or_eq_of_le hij with hlt | heq
  · rcases ((B).flattenBlockEquiv_lt_iff S _ _).mp hlt with hcd | ⟨hcd, hlh⟩
    · have hstep : (c : ℕ) + 1 ≤ (d : ℕ) := Nat.succ_le_of_lt hcd
      have hreal : (c : ℕ) + (1 : ℝ) ≤ (d : ℕ) := by exact_mod_cast hstep
      have hlo := (abs_lt.mp (hvabs l)).1
      have hhi := (abs_lt.mp (hvabs h)).2
      linarith
    · dsimp at hcd hlh
      subst d
      linarith [hv (show l ≤ h from Nat.le_of_lt hlh)]
  · cases ((B).flattenBlockEquiv S).injective heq
    exact le_rfl

end Uniform

end Langlands.NormalizedIntertwining
