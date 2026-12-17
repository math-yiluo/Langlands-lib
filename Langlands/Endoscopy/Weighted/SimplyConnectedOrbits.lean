import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.Index

/-! # Refinement of rational Lie orbits under the simply connected cover -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open MulAction

universe u v w z i

variable {R : Type u} {S : Type v} {V : Type w} {W : Type z} {I : Type i}
  [Group R] [Group S] [MulAction R V] [MulAction R W]

/-- A family meeting every orbit in `C` exactly once. -/
structure LieOrbitRepresentatives (R : Type u) [Group R] [MulAction R V]
    (C : Set V) (X : I → V) : Prop where
  mem : ∀ i, X i ∈ C
  covers : ∀ x ∈ C, ∃ i, x ∈ orbit R (X i)
  separates : ∀ i j, X j ∈ orbit R (X i) → i = j

/-- The orbits of the image of `π : Rsc(F) → R(F)` inside the orbit of `x`. -/
abbrev SCOrbitIndex (π : S →* R) (x : V) :=
  Quotient (Setoid.comap (fun y : orbit R x => y.val) (orbitRel π.range V))

/-- The element `a ∈ A_X` attached to a class in the refinement. -/
def scOrbitTransporter (π : S →* R) (x : V) (c : SCOrbitIndex π x) : R :=
  (Classical.choose (mem_orbit_iff.mp c.out.property))⁻¹

/-- The points in the integrals, with the inverse on the left of `X_SC`. -/
def scOrbitPoint (π : S →* R) (pr : V → W) (X : I → V)
    (c : Σ i, SCOrbitIndex π (X i)) : W :=
  (scOrbitTransporter π (X c.1) c.2)⁻¹ • pr (X c.1)

/-- Refinement over a stable class on which projection to the simply connected
Lie algebra is injective. Finiteness uses a subgroup acting trivially, such
as the connected centre of the ambient group. -/
def SimplyConnectedOrbitsStatement : Prop :=
  ∀ {R : Type u} {S : Type v} {V : Type w} {W : Type z} {I : Type i}
    [Group R] [Group S] [MulAction R V] [MulAction R W]
    (π : S →* R) (C : Set V) (pr : V → W) (X : I → V),
    (∀ r : R, ∀ x ∈ C, r • x ∈ C) →
    (∀ (r : R) (x : V), pr (r • x) = r • pr x) →
    Set.InjOn pr C →
    LieOrbitRepresentatives R C X →
    LieOrbitRepresentatives π.range (pr '' C) (scOrbitPoint π pr X) ∧
    (∀ i, Function.Injective (scOrbitTransporter π (X i))) ∧
    (∀ (Z : Subgroup R), (∀ r ∈ Z, ∀ x : V, r • x = x) →
      (π.range ⊔ Z).FiniteIndex → Finite I → Finite (Σ i, SCOrbitIndex π (X i)))

end Langlands.Endoscopy.Weighted
