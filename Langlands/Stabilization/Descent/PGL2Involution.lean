import Langlands.Covering.BrylinskiDeligne.PGL2ScalarGraph
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Index

/-! # The two components at a projective involution and the adjacent stable classes -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Matrix
open Covering.BrylinskiDeligne.PGL2ScalarGraph

namespace PGL2Involution

abbrev GL2 (k : Type) [Field k] := GL (Fin 2) k
abbrev PGL2 (k : Type) [Field k] := ProjGenLinGroup (Fin 2) k

variable (k : Type) [Field k]

def M : GL2 k := swapMatrix (-1)
def epsilon : PGL2 k := ProjGenLinGroup.mk (M k)

def reflection : GL2 k :=
  ⟨!![1, 0; 0, -1], !![1, 0; 0, -1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

def upstairs : Subgroup (GL2 k) := Subgroup.centralizer {M k}
def torus : Subgroup (PGL2 k) := (upstairs k).map ProjGenLinGroup.mk
def full : Subgroup (PGL2 k) := Subgroup.centralizer {epsilon k}

/-- The component cosets in the group of field points. -/
abbrev Components := (full k) ⧸ ((torus k).subgroupOf (full k))

/-- The parameter on the open chart of the torus about the involution. -/
def nearby (t : k) (h : t ^ 2 + 1 ≠ 0) : GL2 k :=
  GeneralLinearGroup.mkOfDetNeZero !![t, -1; 1, t] (by simpa [det_fin_two, sq] using h)

/-- MW I.4.4 (st1), with the torus as connected centralizer and trivial centre. -/
def Stable (a b : PGL2 k) : Prop :=
  let L := AlgebraicClosure k
  let j : PGL2 k →* PGL2 L := ProjGenLinGroup.map (algebraMap k L)
  ∃ y : PGL2 L, y⁻¹ * j a * y = j b ∧
    ∀ σ : L ≃ₐ[k] L, y * (ProjGenLinGroup.map σ.toRingEquiv.toRingHom y)⁻¹ ∈ torus L

end PGL2Involution

open PGL2Involution

/-- The field-point calculation, including both signs in the scalar fibre. -/
def PGL2InvolutionStatement : Prop :=
  ∀ (k : Type) [Field k] [CharZero k],
    epsilon k ≠ 1 ∧ epsilon k ^ 2 = 1 ∧
    (∀ g : GL2 k, g ∈ upstairs k ↔ ∃ a b : k,
      (g : Matrix (Fin 2) (Fin 2) k) = !![a, -b; b, a]) ∧
    (∀ c : kˣ, IsConj (M k) (GeneralLinearGroup.scalar (Fin 2) c * M k) ↔
      c = 1 ∨ c = -1) ∧
    reflection k * M k * (reflection k)⁻¹ = GeneralLinearGroup.scalar (Fin 2) (-1) * M k ∧
    (let d := ProjGenLinGroup.mk (reflection k)
     d ∉ torus k ∧ (∀ g : PGL2 k, g ∈ full k ↔ g ∈ torus k ∨ g * d ∈ torus k) ∧
     (∀ g ∈ torus k, d * g * d⁻¹ = g⁻¹) ∧
     (∃ g ∈ torus k, ¬ Commute d g)) ∧
    Nat.card (Components k) = 2 ∧
    ∀ (t : k) (h : t ^ 2 + 1 ≠ 0),
      let a := ProjGenLinGroup.mk (nearby k t h)
      (t = 0 → a = epsilon k) ∧
      (t ≠ 0 → Subgroup.centralizer ({a} : Set (PGL2 k)) = torus k) ∧
      ∀ b : PGL2 k, Stable k a b ↔ IsConj a b

end Langlands.Stabilization.Descent
