import Langlands.Endoscopy.GenericIntertwining.BlockJacquet
import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentTwoBlock

/-! # The Jacquet cells of the two orderings of two blocks

Coordinates of the domains of the Jacquet cells of the shapes `(m+1, n+1)` and `(n+1, m+1)`,
and the relation between the longest representative and Shahidi's permutation `w_(m,n)` in the
induced models. -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open GeneralLinear NormalizedIntertwining

universe u w

section Geometry

variable {m n : ℕ} (R : Type*) [CommRing R]

local notation "B₀" => Shahidi.twoBlocks (m + 1) (n + 1) (Nat.succ_pos m) (Nat.succ_pos n)
local notation "τ" => (Equiv.swap (0 : Fin 2) (1 : Fin 2) : Equiv.Perm (Fin 2))

theorem twoBlocks_reverse_index_zero (a : Fin (n + 1)) :
    (B₀).reverse.index (0 : Fin 2) a = Fin.cast (Nat.add_comm (n + 1) (m + 1)) (a.castAdd (m + 1)) := by
  apply Fin.ext
  change ((B₀).reverse.indexEquiv ⟨(0 : Fin 2), a⟩).val = a.val
  rw [BlockShape.indexEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    finSigmaFinEquiv_apply]
  simp

theorem twoBlocks_reverse_index_one (b : Fin (m + 1)) :
    (B₀).reverse.index (1 : Fin 2) b = Fin.cast (Nat.add_comm (n + 1) (m + 1)) (b.natAdd (n + 1)) :=
  Fin.ext rfl

theorem permutedTwoBlocks_reverse_index_zero (a : Fin (m + 1)) :
    ((permutedShape B₀ τ).reverse).index (0 : Fin 2) a = a.castAdd (n + 1) := by
  apply Fin.ext
  change ((permutedShape B₀ τ).reverse.indexEquiv ⟨(0 : Fin 2), a⟩).val = a.val
  rw [BlockShape.indexEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    finSigmaFinEquiv_apply]
  simp

theorem permutedTwoBlocks_reverse_index_one (b : Fin (n + 1)) :
    ((permutedShape B₀ τ).reverse).index (1 : Fin 2) b = b.natAdd (m + 1) :=
  Fin.ext rfl

/-- The rectangular coordinates of an element of the radical of the reversed shape
`(n+1, m+1)`. -/
def reverseCoordinates (g : GeneralLinear (m + 1 + (n + 1)) R) :
    Matrix (Fin (n + 1)) (Fin (m + 1)) R :=
  fun a b => g (Fin.cast (Nat.add_comm (n + 1) (m + 1)) (a.castAdd (m + 1)))
    (Fin.cast (Nat.add_comm (n + 1) (m + 1)) (b.natAdd (n + 1)))

/-- An element of the domain of the Jacquet cell of `(m+1, n+1)` is Shahidi's `u'(X)` for its
rectangular coordinates `X`. -/
theorem eq_intertwiningUnipotent_of_mem_reverse {g : GeneralLinear (m + 1 + (n + 1)) R}
    (hg : g ∈ (B₀).reverse.unipotentSubgroup R) :
    g = Shahidi.intertwiningUnipotent (m + 1) (n + 1) R (reverseCoordinates R g) := by
  obtain ⟨hP, hd⟩ := ((B₀).reverse.mem_unipotentSubgroup_iff R g).mp hg
  have hP' := ((B₀).reverse.mem_parabolic_iff R g).mp hP
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  obtain ⟨i, rfl⟩ := (finCongr (Nat.add_comm (n + 1) (m + 1))).surjective i
  obtain ⟨j, rfl⟩ := (finCongr (Nat.add_comm (n + 1) (m + 1))).surjective j
  change g (Fin.cast (Nat.add_comm (n + 1) (m + 1)) i)
      (Fin.cast (Nat.add_comm (n + 1) (m + 1)) j) =
    Shahidi.upper (n + 1) (m + 1) R (reverseCoordinates R g) i j
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · rename_i x y
    rw [Shahidi.upper_first_first, ← twoBlocks_reverse_index_zero, ← twoBlocks_reverse_index_zero]
    exact hd (0 : Fin 2) x y
  · rename_i x y
    rw [Shahidi.upper_first_second]
    rfl
  · rename_i x y
    rw [Shahidi.upper_second_first, ← twoBlocks_reverse_index_one, ← twoBlocks_reverse_index_zero]
    exact hP' (1 : Fin 2) (0 : Fin 2) x y (show (0 : Fin 2) < 1 by decide)
  · rename_i x y
    rw [Shahidi.upper_second_second, ← twoBlocks_reverse_index_one, ← twoBlocks_reverse_index_one]
    exact hd (1 : Fin 2) x y

/-- The rectangular coordinates of an element of the radical of the reversed shape
`(m+1, n+1)`. -/
def upperCoordinates (g : GeneralLinear (m + 1 + (n + 1)) R) :
    Matrix (Fin (m + 1)) (Fin (n + 1)) R :=
  fun a b => g (a.castAdd (n + 1)) (b.natAdd (m + 1))

/-- An element of the domain of the Jacquet cell of the exchanged shape is Shahidi's `u(X)` for
its rectangular coordinates `X`. -/
theorem eq_upper_of_mem_permuted_reverse {g : GeneralLinear (m + 1 + (n + 1)) R}
    (hg : g ∈ ((permutedShape B₀ τ).reverse).unipotentSubgroup R) :
    g = Shahidi.upper (m + 1) (n + 1) R (upperCoordinates R g) := by
  obtain ⟨hP, hd⟩ := (((permutedShape B₀ τ).reverse).mem_unipotentSubgroup_iff R g).mp hg
  have hP' := (((permutedShape B₀ τ).reverse).mem_parabolic_iff R g).mp hP
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · rename_i x y
    rw [Shahidi.upper_first_first, ← permutedTwoBlocks_reverse_index_zero,
      ← permutedTwoBlocks_reverse_index_zero]
    exact hd (0 : Fin 2) x y
  · rename_i x y
    rw [Shahidi.upper_first_second]
    rfl
  · rename_i x y
    rw [Shahidi.upper_second_first, ← permutedTwoBlocks_reverse_index_one,
      ← permutedTwoBlocks_reverse_index_zero]
    exact hP' (1 : Fin 2) (0 : Fin 2) x y (show (0 : Fin 2) < 1 by decide)
  · rename_i x y
    rw [Shahidi.upper_second_second, ← permutedTwoBlocks_reverse_index_one,
      ← permutedTwoBlocks_reverse_index_one]
    exact hd (1 : Fin 2) x y

end Geometry

/-- Exchanging two blocks and exchanging them back gives inverse coordinate permutations. -/
theorem coordinatePerm_permutedShape_swap {N : ℕ} (B : BlockShape N) (i j : Fin B.length) :
    coordinatePerm (permutedShape B (Equiv.swap i j)) (Equiv.swap i j) =
      (coordinatePerm B (Equiv.swap i j))⁻¹ := by
  have h₁ : coordinatePerm B (1 : Equiv.Perm (Fin B.length)) = 1 := by
    apply inv_injective
    apply Equiv.ext
    intro a
    obtain ⟨⟨k, c⟩, rfl⟩ := B.indexEquiv.surjective a
    exact B.blockPermutation_symm_index (1 : Equiv.Perm (Fin B.length)) k c
  have h := coordinatePerm_mul B (Equiv.swap i j) (Equiv.swap i j)
  rw [show Equiv.swap i j * Equiv.swap i j = 1 from Equiv.swap_mul_self _ _, h₁] at h
  exact eq_inv_of_mul_eq_one_left h.symm

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}

local notation "T₀" => F.canonicalTopologicalData


variable {m n : ℕ}

local notation "B₀" => Shahidi.twoBlocks (m + 1) (n + 1) (Nat.succ_pos m) (Nat.succ_pos n)
local notation "τ" => (Equiv.swap (0 : Fin 2) (1 : Fin 2) : Equiv.Perm (Fin 2))

theorem revPerm_two : (Fin.revPerm : Equiv.Perm (Fin 2)) = Equiv.swap 0 1 :=
  Equiv.ext fun i => by fin_cases i <;> rfl

theorem long_twoBlocks : BlockModels.long F B₀ = weylRepresentative B₀ τ :=
  (BlockModels.long_eq F B₀).trans (congrArg (weylRepresentative (F := F) B₀) revPerm_two)

theorem long_permutedTwoBlocks :
    BlockModels.long F (permutedShape B₀ τ) = weylRepresentative (permutedShape B₀ τ) τ :=
  (BlockModels.long_eq F (permutedShape B₀ τ)).trans
    (congrArg (weylRepresentative (F := F) (permutedShape B₀ τ)) revPerm_two)

set_option maxHeartbeats 1000000 in
/-- The permutation underlying the exchange of the swapped shape is the inverse of Shahidi's
`w_(m,n)`. -/
theorem permutation_permutedTwoBlocks_swap_inv :
    (permutation (m + 1 + (n + 1)) F.Carrier
      (coordinatePerm (permutedShape B₀ τ) τ))⁻¹ =
      (Shahidi.blockWeyl (m + 1) (n + 1) F.Carrier)⁻¹ := by
  have hw := coordinatePerm_permutedShape_swap B₀ (0 : Fin 2) (1 : Fin 2)
  refine (congrArg (fun σ => (permutation (m + 1 + (n + 1)) F.Carrier σ)⁻¹) hw).trans ?_
  refine (congrArg (·⁻¹) (permutation_inv (m + 1 + (n + 1)) F.Carrier (coordinatePerm B₀ τ)).symm).trans ?_
  exact congrArg (·⁻¹)
    (permutation_twoBlocks_swap_inv (R := F.Carrier) (Nat.succ_pos m) (Nat.succ_pos n))

set_option maxHeartbeats 1000000 in
/-- Evaluation after the inverse of the longest representative of `(m+1, n+1)` is the
evaluation after Shahidi's `w_(m,n)`, up to the sign `ω₀(-1)^(n+1)`. -/
theorem inducedEval_long_inv_mul
    (π : Blocks.{u, w} T₀ B₀) {ω : Fin 2 → (F.Carrierˣ →* ℂˣ)}
    (hω : letI := F.canonicalTopologicalData.topology
      ∀ k, Classification.HasScalarCharacter (π k).representation GeneralLinear.scalar (ω k))
    (s : Fin 2 → ℂ) (f : induced T₀ B₀ π s) (x : GeneralLinear (m + 1 + (n + 1)) F.Carrier) :
    inducedEval f ((BlockModels.long F B₀)⁻¹ * x) =
      ((ω 0 (-1) : ℂ) ^ (n + 1)) •
        inducedEval f (Shahidi.blockWeyl (m + 1) (n + 1) F.Carrier * x) := by
  have h := inducedEval_adjacentLift_inv_mul T₀ B₀ (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl π
    hω s f x
  refine (congrArg (fun y => inducedEval f (y⁻¹ * x)) long_twoBlocks).trans (h.trans ?_)
  exact congrArg₂ (· • ·) (prod_adjacentLiftSigns (F := F) B₀ (0 : Fin 2) (1 : Fin 2) ω)
    (congrArg (fun y => inducedEval f (y * x))
      (permutation_twoBlocks_swap_inv (R := F.Carrier) (Nat.succ_pos m) (Nat.succ_pos n)))

set_option maxHeartbeats 1000000 in
/-- Evaluation after the inverse of the longest representative of `(n+1, m+1)` is the
evaluation after `w_(m,n)⁻¹`, up to the sign `ω₁(-1)^(m+1)`. -/
theorem inducedEval_long_inv_mul_permuted
    (π : Blocks.{u, w} T₀ B₀) {ω : Fin 2 → (F.Carrierˣ →* ℂˣ)}
    (hω : letI := F.canonicalTopologicalData.topology
      ∀ k, Classification.HasScalarCharacter (π k).representation GeneralLinear.scalar (ω k))
    (s : Fin 2 → ℂ) (f : induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π) s)
    (x : GeneralLinear (m + 1 + (n + 1)) F.Carrier) :
    inducedEval f ((BlockModels.long F (permutedShape B₀ τ))⁻¹ * x) =
      ((ω 1 (-1) : ℂ) ^ (m + 1)) •
        inducedEval f ((Shahidi.blockWeyl (m + 1) (n + 1) F.Carrier)⁻¹ * x) := by
  have h := inducedEval_adjacentLift_inv_mul T₀ (permutedShape B₀ τ) (i := (0 : Fin 2))
    (j := (1 : Fin 2)) rfl (permutedBlocks (T := T₀) (B := B₀) τ π) (ω := fun k => ω (τ⁻¹ k))
    (fun k => hω (τ⁻¹ k)) s f x
  refine (congrArg (fun y => inducedEval f (y⁻¹ * x)) long_permutedTwoBlocks).trans (h.trans ?_)
  exact congrArg₂ (· • ·) (prod_adjacentLiftSigns_permuted (F := F) B₀ (0 : Fin 2) (1 : Fin 2) ω)
    (congrArg (fun y => inducedEval f (y * x)) permutation_permutedTwoBlocks_swap_inv)

end Padic

end Langlands.Endoscopy.GenericIntertwining
