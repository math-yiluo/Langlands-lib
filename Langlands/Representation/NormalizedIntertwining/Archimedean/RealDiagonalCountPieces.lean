import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalCountProjection

/-! # Exterior counts on the diagonal tensor -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric LeviTensor Langlands.Automorphic
open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean.Kostant
open UniversalEnvelopingAlgebra
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : ℕ} (B : BlockShape N) (p q : Fin B.length) {d m : ℕ}

/-- Total number of occurrences in one block across the exterior slots. -/
def realDiagonalEntries (v : Fin m → TranslationSubset N d) : ℕ :=
  ∑ j, ((v j).val.filter fun i => B.coordinateBlock i = p).card

/-- All indices in the exterior slots are supported on the specified block. -/
def RealDiagonalSupported (v : Fin m → TranslationSubset N d) : Prop :=
  ∀ j, ∀ i ∈ (v j).val, B.coordinateBlock i = p

theorem realDiagonalEntries_add (hne : p ≠ q) (hall : ∀ a, a = p ∨ a = q)
    (v : Fin m → TranslationSubset N d) :
    realDiagonalEntries B p v + realDiagonalEntries B q v = d*m := by
  have he (i : Fin N) : B.coordinateBlock i = q ↔ ¬ B.coordinateBlock i = p := by
    rcases hall (B.coordinateBlock i) with h | h <;> simp [h,hne,hne.symm]
  unfold realDiagonalEntries
  simp_rw [he]
  rw [← Finset.sum_add_distrib]
  simp [Finset.card_filter_add_card_filter_not, Nat.mul_comm]

theorem realDiagonalSupported_of_zero (hall : ∀ a, a = p ∨ a = q)
    (v : Fin m → TranslationSubset N d) (h : realDiagonalEntries B q v = 0) :
    RealDiagonalSupported B p v := by
  intro j i hi
  refine (hall _).resolve_right fun he => ?_
  have hj := Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mp h j (Finset.mem_univ _)
  exact (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi,he⟩⟩).ne' hj

variable {B} (π : Blocks ℝ B) (u : TranslationFrame N) (d m : ℕ)
local notation "V" => (Block.KFinite (π p) ⊗[ℂ] Block.KFinite (π q))
local notation "F" => u.pair d m
local notation "Y" => V ⊗[ℂ] ModuleRep.Space F

/-- The basis of the ambient coefficient obtained from ordinary coordinates. -/
def realDiagonalBasis := (translationTensorBasis N d m).map (u.chart d m)

/-- One basis vector on the finite factor, arbitrary block vectors on the other. -/
def realDiagonalPiece (v : TranslationTensorIndex N d m) : Submodule ℂ Y :=
  LinearMap.range ((TensorProduct.mk ℂ V (F).Space).flip (realDiagonalBasis u d m v))

/-- The diagonal pieces span, and the pieces with both counts zero on the
second block are supported on the first. -/
def RealDiagonalCountPiecesStatement : Prop :=
  (∀ a, a = p ∨ a = q) →
  (∀ S : Submodule ℂ Y, (∀ v, realDiagonalPiece p q π u d m v ≤ S) → S = ⊤) ∧
  ∀ v : TranslationTensorIndex N d m,
    realDiagonalEntries B q (Prod.fst ∘ v) = 0 → realDiagonalEntries B q (Prod.snd ∘ v) = 0 →
    RealDiagonalSupported B p (Prod.fst ∘ v) ∧ RealDiagonalSupported B p (Prod.snd ∘ v)

theorem realDiagonalCountPieces : RealDiagonalCountPiecesStatement p q π u d m := by
  intro hall
  refine ⟨?_,fun v h₁ h₂ => ⟨realDiagonalSupported_of_zero B p q hall _ h₁,
    realDiagonalSupported_of_zero B p q hall _ h₂⟩⟩
  intro S hs
  apply top_unique
  intro x hx
  clear hx
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact S.add_mem hx hy
  | tmul x y =>
    let A := realDiagonalBasis u d m
    have he := A.sum_repr y
    rw [← he,TensorProduct.tmul_sum]
    apply S.sum_mem
    intro i _
    rw [← TensorProduct.smul_tmul]
    exact hs i ⟨_,rfl⟩

#check RealDiagonalCountPiecesStatement
end Langlands.NormalizedIntertwining.Archimedean
