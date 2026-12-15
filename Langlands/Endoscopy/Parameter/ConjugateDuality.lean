import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.Group

/-!
# Conjugate self-duality of complex matrix representations

Mok §2.2 (2.2.3)–(2.2.6) and AGIKMS §1.5, pp. 19–20.
-/

noncomputable section
namespace Langlands.Endoscopy.Parameter

open Matrix

universe u v

/-- The action `c x = w⁻¹ x w` and square `d = w²` of a lift. -/
structure ConjugationData (Γ : Type u) [Group Γ] where
  c : MulAut Γ
  d : Γ
  fixed : c d = d
  twice : ∀ x, c (c x) = d⁻¹ * x * d

namespace ConjugationData

variable {Γ : Type u} [Group Γ]

/-- Ordinary self-duality. -/
def untwisted (Γ : Type u) [Group Γ] : ConjugationData Γ where
  c := 1
  d := 1
  fixed := rfl
  twice x := by simp

/-- In particular one may use an outside lift for a normal subgroup of index two. -/
def ofLift (H : Subgroup Γ) [H.Normal] (w : Γ) (hw : w ^ 2 ∈ H) : ConjugationData H where
  c := (MulAut.conjNormal w).symm
  d := ⟨w ^ 2, hw⟩
  fixed := by
    apply Subtype.ext
    simp only [MulAut.conjNormal_symm_apply]
    group
  twice x := by
    apply Subtype.ext
    simp only [MulAut.conjNormal_symm_apply, Subgroup.coe_mul, Subgroup.coe_inv, pow_two]
    group

/-- Extend conjugation trivially on a further factor, e.g. an SL₂ factor. -/
def prodTrivial (D : ConjugationData Γ) (S : Type v) [Group S] : ConjugationData (Γ × S) where
  c := D.c.prodCongr (MulEquiv.refl S)
  d := (D.d, 1)
  fixed := Prod.ext D.fixed rfl
  twice x := Prod.ext (D.twice x.1) (by simp; rfl)

/-- Replace the lift `w` by `w a`. -/
def changeLift (D : ConjugationData Γ) (a : Γ) : ConjugationData Γ where
  c := D.c.trans (MulAut.conj a⁻¹)
  d := D.d * D.c a * a
  fixed := by
    simp only [MulEquiv.trans_apply, MulAut.conj_apply, map_mul, D.fixed, D.twice]
    group
  twice x := by
    simp only [MulEquiv.trans_apply, MulAut.conj_apply, map_mul, D.twice, inv_inv]
    rw [map_inv]
    group

end ConjugationData

variable {Γ : Type u} [Group Γ] {N : ℕ}

/-- Intertwining `ρ` with the dual of its conjugate, without a parity condition. -/
def IsConjugateSelfDual (D : ConjugationData Γ) (ρ : Γ →* GL (Fin N) ℂ) : Prop :=
  ∃ A : GL (Fin N) ℂ, ∀ g, A.val * (ρ g).val = (((ρ (D.c g))⁻¹).val)ᵀ * A.val

/-- Mok's pairing, with the conjugate representation acting on the first argument. -/
def IsInvariantPairing (D : ConjugationData Γ) (ρ : Γ →* GL (Fin N) ℂ)
    (B : LinearMap.BilinForm ℂ (Fin N → ℂ)) : Prop :=
  B.Nondegenerate ∧ ∀ g x y, B ((ρ (D.c g)).val *ᵥ x) ((ρ g).val *ᵥ y) = B x y

/-- Existence of a form of the given parity. The form may depend on the sign. -/
def HasParity (D : ConjugationData Γ) (ρ : Γ →* GL (Fin N) ℂ) (ε : ℂ) : Prop :=
  (ε = 1 ∨ ε = -1) ∧ ∃ B : LinearMap.BilinForm ℂ (Fin N → ℂ),
    IsInvariantPairing D ρ B ∧ ∀ x y, B x y = ε * B y ((ρ D.d).val *ᵥ x)

/-- The two equations in Mok (2.2.6), with an invertible Gram matrix. -/
def HasMatrixParity (D : ConjugationData Γ) (ρ : Γ →* GL (Fin N) ℂ) (ε : ℂ) : Prop :=
  (ε = 1 ∨ ε = -1) ∧ ∃ A : GL (Fin N) ℂ,
    (∀ g, ((ρ (D.c g)).val)ᵀ * A.val * (ρ g).val = A.val) ∧
    (A.val)ᵀ = ε • (A.val * (ρ D.d).val)

/-- The dual standard representation for odd special orthogonal groups is symplectic. -/
def ForOddSO (n : ℕ) (ρ : Γ →* GL (Fin (2 * n)) ℂ) : Prop :=
  HasParity (.untwisted Γ) ρ (-1) ∧ GeneralLinearGroup.det.comp ρ = 1

/-- The dual standard representation for symplectic groups is odd orthogonal. -/
def ForSp (n : ℕ) (ρ : Γ →* GL (Fin (2 * n + 1)) ℂ) : Prop :=
  HasParity (.untwisted Γ) ρ 1 ∧ GeneralLinearGroup.det.comp ρ = 1

/-- Full even orthogonal group with discriminant character `η`, possibly trivial. -/
def ForEvenO (n : ℕ) (η : Γ →* ℂˣ) (ρ : Γ →* GL (Fin (2 * n)) ℂ) : Prop :=
  HasParity (.untwisted Γ) ρ 1 ∧ GeneralLinearGroup.det.comp ρ = η

/-- Unitary group in the standard base change convention. -/
def ForUnitary (D : ConjugationData Γ) (n : ℕ) (ρ : Γ →* GL (Fin n) ℂ) : Prop :=
  HasParity D ρ ((-1 : ℂ) ^ (n - 1))

end Langlands.Endoscopy.Parameter
