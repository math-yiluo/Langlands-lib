import Langlands.Endoscopy.ECR.BlockExtension
import Langlands.Representation.Parabolic.ThreeBlockRefinementGeometry

/-! # The symmetric general linear parabolic, including middle rank zero -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open GeneralLinear TwistedAubert Parabolic Shahidi
universe u v
variable {d : ℕ} (hd : 0 < d)

/-- Only positive blocks are included in the shape. -/
abbrev blocks : (m : ℕ) → BlockShape (d + m + d)
  | 0 => twoBlocks d d hd hd
  | m + 1 => threeBlocksRight d (m + 1) d hd (Nat.succ_pos _) hd

private theorem cut_iff (m : ℕ) (a : Fin (d + m + d - 1)) :
    a ∈ (blocks hd m).cuts ↔ a.val + 1 = d ∨ a.val + 1 = d + m := by
  rw [BlockShape.mem_cuts_iff, Composition.boundaries, Finset.mem_map]
  simp only [Finset.mem_univ, true_and, Fin.ext_iff]
  cases m with
  | zero =>
    change (∃ j : Fin 3, ([d,d].take j.val).sum = a.val + 1) ↔ _
    constructor
    · rintro ⟨j,hj⟩
      fin_cases j <;> simp at hj <;> omega
    · intro h
      exact ⟨1, by simpa using (show d = a.val + 1 by omega)⟩
  | succ m =>
    change (∃ j : Fin 4, ([d,m+1,d].take j.val).sum = a.val + 1) ↔ _
    constructor
    · rintro ⟨j,hj⟩
      fin_cases j <;> simp at hj <;> omega
    · rintro (h|h)
      · exact ⟨1, by simpa using h.symm⟩
      · exact ⟨2, by simpa using h.symm⟩

theorem stable (m : ℕ) : reflect (blocks hd m).cuts = (blocks hd m).cuts := by
  ext a
  rw [reflect, Finset.mem_map]
  constructor
  · rintro ⟨b,hb,rfl⟩
    change b.rev ∈ _
    rw [cut_iff] at hb ⊢
    simp only [Fin.val_rev]
    omega
  · intro ha
    refine ⟨a.rev,?_,Fin.rev_rev _⟩
    rw [cut_iff] at ha ⊢
    simp only [Fin.val_rev]
    omega

variable (R : Type v) [CommRing R]

/-- The outer pair, in its original order, followed by the middle block. -/
abbrev Product (d m : ℕ) (R : Type v) [CommRing R] :=
  (GeneralLinear d R × GeneralLinear d R) × GeneralLinear m R

private theorem zero_eq (g : GeneralLinear 0 R) : g = 1 := by
  ext i
  exact Fin.elim0 i

def coordinates : (m : ℕ) → (blocks hd m).Levi R ≃* Product d m R
  | 0 => {
    toFun := fun g => ((g 0,g 1),1)
    invFun := fun g => (twoBlockLeviEquiv hd hd R).symm g.1
    left_inv := fun g => (twoBlockLeviEquiv hd hd R).symm_apply_apply g
    right_inv := fun g => Prod.ext rfl (zero_eq R g.2).symm
    map_mul' := fun _ _ => Prod.ext rfl (one_mul _).symm }
  | m + 1 => {
    toFun := fun g => ((g 0,g 2),g 1)
    invFun := fun g => Fin.cons g.1.1 (Fin.cons g.2 (Fin.cons g.1.2 finZeroElim))
    left_inv := by
      intro g
      funext i
      fin_cases i <;> rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl }

variable [TopologicalSpace R]

def continuousCoordinates (m : ℕ) : (blocks hd m).Levi R ≃ₜ* Product d m R where
  toMulEquiv := coordinates hd R m
  continuous_toFun := by
    cases m with
    | zero =>
      change Continuous (fun g : (twoBlocks d d hd hd).Levi R => ((g 0,g 1),(1 : GeneralLinear 0 R)))
      fun_prop
    | succ m =>
      change Continuous (fun g : (threeBlocksRight d (m+1) d hd (Nat.succ_pos _) hd).Levi R =>
        ((g 0,g 2),g 1))
      fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    cases m with
    | zero =>
      fin_cases i
      · change Continuous (fun x : Product d 0 R => x.1.1)
        fun_prop
      · change Continuous (fun x : Product d 0 R => x.1.2)
        fun_prop
    | succ m =>
      fin_cases i
      · change Continuous (fun x : Product d (m+1) R => x.1.1)
        fun_prop
      · change Continuous (fun x : Product d (m+1) R => x.2)
        fun_prop
      · change Continuous (fun x : Product d (m+1) R => x.1.2)
        fun_prop

section Local
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} (D : E.TopologicalData)
    {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : letI := D.topology; Continuous σ)

/-- Restrict the pinned twist to the symmetric Levi, preserving the normalizing character. -/
def pinned (m : ℕ) : BlockTwist D (blocks hd m) (glTwist σ (d + m + d) hσ) := by
  have h := BlockTwist.pinned D σ hσ hc _ (stable hd m)
  rw [Aubert.ActualCutComplex.shape, BlockShape.cutEquiv_symm_cuts] at h
  exact h

end Local
end Langlands.Endoscopy.ECR.SymmetricBlocks
