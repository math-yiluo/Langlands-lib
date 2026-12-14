import Langlands.Representation.Archimedean.ChevalleyEilenbergSquare
import Langlands.Representation.RealReductive.ZuckermanCohomology

/-! # Cartan identities on pairings of cochains -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean
open private contract lieDerivative contract_d_zero contract_d_succ contract_lieDerivative
  lieDerivative_apply from Langlands.Representation.Archimedean.ChevalleyEilenbergSquare

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]

/-- Families of alternating cochains in all nonnegative degrees. -/
abbrev CochainFamily (L V : Type*) [AddCommGroup L] [Module ℂ L] [AddCommGroup V] [Module ℂ V] :=
  ∀ q : ℕ, L [⋀^Fin q]→ₗ[ℂ] V

namespace CochainFamily

local notation "C" => CochainFamily L V

variable (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- Parity operator. -/
def parity : Module.End ℂ C where
  toFun f q := (-1 : ℂ) ^ q • f q
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' c f := funext fun q => smul_comm ((-1 : ℂ) ^ q) c (f q)

/-- Contraction in the first argument. -/
def ins (X : L) : Module.End ℂ C where
  toFun f q := (f (q + 1)).curryLeft X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The cochain differential, extended by zero into degree zero. -/
def diff : Module.End ℂ C where
  toFun f
    | 0 => 0
    | q + 1 => chevalleyEilenbergD π q (f q)
  map_add' f g := by funext q; cases q <;> simp
  map_smul' c f := by funext q; cases q <;> simp

/-- The Lie derivative acting on each degree. -/
def deriv (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (X : L) : Module.End ℂ C where
  toFun f q := lieDerivative π X q (f q)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' c f := funext fun q => map_smul (lieDerivative π X q) c (f q)

theorem deriv_apply (X : L) (f : C) (q : ℕ) (x : Fin q → L) :
    deriv π X f q x = π X (f q x) - ∑ i, f q (Function.update x i ⁅X, x i⁆) :=
  lieDerivative_apply π X q (f q) x

theorem ins_add (X Y : L) (f : C) : ins (X + Y) f = ins X f + ins Y f :=
  funext fun q => map_add (f (q + 1)).curryLeft X Y

theorem ins_smul (c : ℂ) (X : L) (f : C) : ins (c • X) f = c • ins X f :=
  funext fun q => map_smul (f (q + 1)).curryLeft c X

theorem parity_parity (f : C) : parity (parity f) = f := by
  funext q
  change (-1 : ℂ) ^ q • ((-1 : ℂ) ^ q • f q) = _
  rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

theorem ins_parity (X : L) (f : C) : ins X (parity f) = -parity (ins X f) := by
  funext q
  change (((-1 : ℂ) ^ (q + 1)) • f (q + 1)).curryLeft X = -((-1 : ℂ) ^ q • (f (q + 1)).curryLeft X)
  rw [pow_succ, mul_neg_one, AlternatingMap.curryLeft_smul, LinearMap.smul_apply, neg_smul]

theorem diff_parity (f : C) : diff π (parity f) = -parity (diff π f) := by
  funext q
  cases q with
  | zero => simp [diff, parity]
  | succ q =>
    change chevalleyEilenbergD π q ((-1 : ℂ) ^ q • f q) =
      -((-1 : ℂ) ^ (q + 1) • chevalleyEilenbergD π q (f q))
    rw [map_smul, pow_succ, mul_neg_one, neg_smul, neg_neg]

theorem deriv_parity (X : L) (f : C) : deriv π X (parity f) = parity (deriv π X f) :=
  funext fun q => map_smul (lieDerivative π X q) ((-1 : ℂ) ^ q) (f q)

theorem ins_ins (X : L) (f : C) : ins X (ins X f) = 0 := by
  funext q
  change ((f (q + 2)).curryLeft X).curryLeft X = 0
  simp

theorem ins_diff (X : L) (f : C) : ins X (diff π f) = deriv π X f - diff π (ins X f) := by
  funext q
  cases q with
  | zero =>
    change contract 0 X (chevalleyEilenbergD π 0 (f 0)) = lieDerivative π X 0 (f 0) - 0
    rw [sub_zero, contract_d_zero]
  | succ q => exact contract_d_succ π X q (f (q + 1))

theorem ins_deriv (X Y : L) (f : C) :
    ins Y (deriv π X f) = deriv π X (ins Y f) - ins ⁅X,Y⁆ f :=
  funext fun q => contract_lieDerivative π X Y q (f (q + 1))

/-- A sesquilinear functional on two families of cochains. -/
abbrev Pairing (L V : Type*) [AddCommGroup L] [Module ℂ L] [AddCommGroup V] [Module ℂ V] :=
  CochainFamily L V →ₗ[ℂ] CochainFamily L V →ₗ⋆[ℂ] ℂ

local notation "P" => Pairing L V

/-- Precomposition in two arguments. -/
def pre (A B : Module.End ℂ C) : Module.End ℂ P where
  toFun p := {
    toFun f := (p (A f)).comp B
    map_add' f g := by apply LinearMap.ext; intro x; simp
    map_smul' c f := by apply LinearMap.ext; intro x; simp }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (σ : L →ₗ⋆[ℂ] L)

/-- Insertion into the two slots, with the parity sign on the second term. -/
def insertPair (X : L) : Module.End ℂ P :=
  pre (ins X) 1 + pre parity (ins (σ X))

/-- Precompose with the differential of a tensor product complex. -/
def boundary : Module.End ℂ P := pre (diff π) 1 + pre parity (diff π)

/-- Lie derivative on both slots. -/
def actPair (X : L) : Module.End ℂ P := pre (deriv π X) 1 + pre 1 (deriv π (σ X))

theorem insertPair_apply (X : L) (p : P) (f g : C) :
    insertPair σ X p f g = p (ins X f) g + p (parity f) (ins (σ X) g) := rfl

theorem boundary_apply (p : P) (f g : C) :
    boundary π p f g = p (diff π f) g + p (parity f) (diff π g) := rfl

theorem actPair_apply (X : L) (p : P) (f g : C) :
    actPair π σ X p f g = p (deriv π X f) g + p f (deriv π (σ X) g) := rfl

theorem insertPair_add (X Y : L) (p : P) :
    insertPair σ (X + Y) p = insertPair σ X p + insertPair σ Y p := by
  apply LinearMap.ext; intro f; apply LinearMap.ext; intro g
  simp only [insertPair_apply, map_add, ins_add, LinearMap.add_apply]
  abel

theorem insertPair_smul (c : ℂ) (X : L) (p : P) :
    insertPair σ (c • X) p = c • insertPair σ X p := by
  apply LinearMap.ext; intro f; apply LinearMap.ext; intro g
  simp only [insertPair_apply, ins_smul, map_smul, map_smulₛₗ, LinearMap.smul_apply,
    Complex.conj_conj, smul_add]

theorem insertPair_sq (X : L) (p : P) : insertPair σ X (insertPair σ X p) = 0 := by
  apply LinearMap.ext; intro f; apply LinearMap.ext; intro g
  simp only [insertPair_apply, ins_ins, ins_parity, map_neg, LinearMap.neg_apply,
    map_zero, LinearMap.zero_apply]
  abel

theorem insertPair_swap (X Y : L) (p : P) :
    insertPair σ X (insertPair σ Y p) = -insertPair σ Y (insertPair σ X p) := by
  have h := insertPair_sq σ (X + Y) p
  rw [insertPair_add, insertPair_add, map_add, map_add, insertPair_sq, insertPair_sq,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem boundary_insertPair (X : L) (p : P) :
    boundary π (insertPair σ X p) = actPair π σ X p - insertPair σ X (boundary π p) := by
  apply LinearMap.ext; intro f; apply LinearMap.ext; intro g
  simp only [boundary_apply, insertPair_apply, actPair_apply, ins_diff, parity_parity,
    ins_parity, diff_parity, map_sub, LinearMap.sub_apply, map_neg, LinearMap.neg_apply]
  abel

theorem actPair_insertPair (hσ : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X, σ Y⁆) (X Y : L) (p : P) :
    actPair π σ X (insertPair σ Y p) =
      insertPair σ Y (actPair π σ X p) - insertPair σ ⁅X,Y⁆ p := by
  apply LinearMap.ext; intro f; apply LinearMap.ext; intro g
  simp only [actPair_apply, insertPair_apply, ins_deriv, deriv_parity, map_sub,
    LinearMap.sub_apply, hσ]
  abel

end CochainFamily
end Langlands.RealReductive.Zuckerman
