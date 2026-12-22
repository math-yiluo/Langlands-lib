import Mathlib.LinearAlgebra.Determinant

/-! # An unnormalized Pfaffian in paired coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open scoped Matrix
open Equiv

universe u v w

/-- The alternating sum over all orders of the entries in the given pairs.
It retains the multiplicity from reordering pairs and reversing their ends. -/
def pfaffianSum {F : Type u} [Field F] {ι : Type v} [Fintype ι] [DecidableEq ι]
    {J : Type w} [Fintype J] (e : J × Bool ≃ ι) (A : Matrix ι ι F) : F :=
  ∑ σ : Perm ι, Perm.sign σ • ∏ j, A (σ (e (j, false))) (σ (e (j, true)))

/-- Congruence covariance and homogeneity of the paired alternating sum. -/
def PfaffianSumStatement : Prop :=
  ∀ {F : Type u} [Field F] {ι : Type v} [Fintype ι] [DecidableEq ι]
    {J : Type w} [Fintype J] (e : J × Bool ≃ ι) (A : Matrix ι ι F),
    (∀ g : Matrix ι ι F, pfaffianSum e (gᵀ * A * g) = g.det * pfaffianSum e A) ∧
    (∀ c : F, pfaffianSum e (c • A) = c ^ Fintype.card J * pfaffianSum e A)

end Langlands.Endoscopy.Tempered
