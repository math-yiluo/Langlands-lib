import Langlands.LinearAlgebra.Witt.Maslov
import Langlands.Theta.Heisenberg.Schrodinger
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Lagrangians in polarized coordinates

Fintzen–Kaletha, Appendix A.2, Lemma A.2.1. The pairing on
`X × Dual k X` is the polarized form for evaluation, with the first
coordinate evaluated by the second covector in the positive term.
-/

noncomputable section
namespace Langlands.Witt

universe u
open Module (Dual)
open Langlands.HeisenbergGroup (polarizedForm)

/-- A subspace and a symmetric form on it, with arbitrary radical. -/
structure PolarData (k X : Type u) [Field k] [AddCommGroup X] [Module k X] where
  E : Submodule k X
  b : LinearMap.BilinForm k E
  symm : b.IsSymm

namespace PolarData

variable {k X : Type u} [Field k] [AddCommGroup X] [Module k X]
  (P Q : PolarData k X)

/-- The inverse image of the graph of `b` by restriction of covectors to `E`,
viewed in the full polarized space. -/
def subspace : Submodule k (X × Dual k X) :=
  let f := LinearMap.comp P.b (LinearMap.fst k P.E (Dual k X))
  let g := P.E.dualRestrict.comp (LinearMap.snd k P.E (Dual k X))
  (LinearMap.ker (f - g)).map (P.E.subtype.prodMap LinearMap.id)

@[simp] theorem mem_subspace (x : X) (α : Dual k X) :
    (x, α) ∈ P.subspace ↔ ∃ hx : x ∈ P.E, ∀ y : P.E, P.b ⟨x, hx⟩ y = α y := by
  constructor
  · rintro ⟨⟨z, β⟩, h, heq⟩
    change (z.val, β) = (x, α) at heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have he : P.b z - P.E.dualRestrict β = 0 := LinearMap.mem_ker.mp h
    exact ⟨z.property, fun y => DFunLike.congr_fun (sub_eq_zero.mp he) y⟩
  · rintro ⟨hx, h⟩
    refine ⟨(⟨x, hx⟩, α), LinearMap.mem_ker.mpr ?_, rfl⟩
    change P.b ⟨x, hx⟩ - P.E.dualRestrict α = 0
    apply sub_eq_zero.mpr
    ext y
    exact h y

/-- Second minus first, after restriction to the intersection. -/
def difference : QuadraticForm k ↥(P.E ⊓ Q.E) :=
  (LinearMap.BilinMap.toQuadraticMap Q.b).comp (Submodule.inclusion inf_le_right) -
    (LinearMap.BilinMap.toQuadraticMap P.b).comp (Submodule.inclusion inf_le_left)

theorem difference_apply (x : ↥(P.E ⊓ Q.E)) :
    P.difference Q x = Q.b ⟨x, x.property.2⟩ ⟨x, x.property.2⟩ -
      P.b ⟨x, x.property.1⟩ ⟨x, x.property.1⟩ := rfl

end PolarData

/-- The classification, intersections with the two axes, transversality
criteria and graph description in Lemma A.2.1. -/
def PolarCoordinates : Prop :=
  ∀ (k : Type u) [Field k] [Invertible (2 : k)]
    (X : Type u) [AddCommGroup X] [Module k X] [FiniteDimensional k X],
    let η := polarizedForm (Module.Dual.eval k X)
    let H := (⊤ : Submodule k X).prod (⊥ : Submodule k (Dual k X))
    let D := (⊥ : Submodule k X).prod (⊤ : Submodule k (Dual k X))
    (∀ L, IsLagrangian η L → ∃! P : PolarData k X, P.subspace = L) ∧
    ∀ P : PolarData k X,
      IsLagrangian η P.subspace ∧ P.subspace.map (LinearMap.fst k X (Dual k X)) = P.E ∧
      P.subspace ⊓ H = ((LinearMap.ker P.b).map P.E.subtype).prod ⊥ ∧
      P.subspace ⊓ D = (⊥ : Submodule k X).prod P.E.dualAnnihilator ∧
      (IsCompl P.subspace H ↔ P.b.Nondegenerate) ∧
      (IsCompl P.subspace D ↔ P.E = ⊤) ∧
      (P.E = ⊤ → ∃ f : X →ₗ[k] Dual k X, P.subspace = f.graph ∧
        ∀ x y : P.E, f x y = P.b x y)

end Langlands.Witt
