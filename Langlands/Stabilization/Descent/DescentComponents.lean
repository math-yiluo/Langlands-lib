import Langlands.Stabilization.Descent.DescentDoubleClasses
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index

/-! # The rational conjugacy fibre and the fixed component group -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Endoscopy.TwistedConjugacy

variable {Γ I G : Type} [Group Γ] [TopologicalSpace Γ] [Group I] [Group G]
  [MulDistribMulAction Γ I] [MulDistribMulAction Γ G]

/-- The full geometric centralizer, its finite quotient by the descent
subgroup, and the induced actions at a rational representative. -/
structure DescentComponents (D : DescentInclusion Γ I G) where
  Z : Type
  [grpZ : Group Z]
  [actZ : MulDistribMulAction Γ Z]
  i : Z →* G
  inj : Function.Injective i
  equivariant : ∀ σ : Γ, ∀ z, i (σ • z) = σ • i z
  contains : D.j.range ≤ i.range
  Q : Type
  [grpQ : Group Q]
  [actQ : MulDistribMulAction Γ Q]
  [finQ : Finite Q]
  π : Z →* Q
  onto : Function.Surjective π
  kernel : π.ker = D.j.range.comap i
  compatible : ∀ σ : Γ, ∀ z, π (σ • z) = σ • π z

namespace DescentComponents

attribute [instance] grpZ actZ grpQ actQ finQ

variable {D : DescentInclusion Γ I G} (C : DescentComponents D)

/-- The map from rational centralizer points to fixed components. -/
def rational : fixedGroup Γ C.Z →* fixedGroup Γ C.Q :=
  (C.π.comp (fixedGroup Γ C.Z).subtype).codRestrict _ fun z σ => by
    change σ • C.π z.val = C.π z.val
    rw [← C.compatible, z.property σ]

/-- The index of the rational descent subgroup in the rational centralizer. -/
def rationalIndex : ℕ :=
  (D.j.range.comap (C.i.comp (fixedGroup Γ C.Z).subtype)).index

/-- Double classes in (5) of VII.8.4. -/
def fibre := DoubleCoset.mk D.j.range (fixedGroup Γ G) ''
  {y | ∃ z : C.Z, C.i z ∈ D.Y ∧ ∃ g ∈ fixedGroup Γ G, y = C.i z * g}

end DescentComponents

/-- The fixed component quotient, with the rational image distinguished
from the entire group of Galois-fixed components. -/
def DescentComponentsStatement : Prop :=
  ∀ {Γ I G : Type} [Group Γ] [TopologicalSpace Γ] [Group I] [Group G]
    [MulDistribMulAction Γ I] [MulDistribMulAction Γ G]
    (D : DescentInclusion Γ I G) (C : DescentComponents D),
    (∀ z, C.i z ∈ D.Y ↔ C.π z ∈ fixedGroup Γ C.Q) ∧
    (∃ e : (fixedGroup Γ C.Q ⧸ C.rational.range) ≃ C.fibre,
      ∀ z (h : C.π z ∈ fixedGroup Γ C.Q),
        (e (⟨C.π z, h⟩ : fixedGroup Γ C.Q)).val =
          DoubleCoset.mk D.j.range (fixedGroup Γ G) (C.i z)) ∧
    C.fibre.Finite ∧ Nat.card C.rational.range = C.rationalIndex ∧
    Nat.card C.fibre * C.rationalIndex = Nat.card (fixedGroup Γ C.Q)

end Langlands.Stabilization.Descent
