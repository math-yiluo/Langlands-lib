import Langlands.GroupTheory.RestrictedProductLocalCharts
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Adelic generation in the first vanishing lemma of MW VII.7.4 -/

set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Filter Set
open scoped RestrictedProduct

universe u v

namespace DescentGeneration

variable {ι : Type u} {I : ι → Type v} [∀ i, Group (I i)] (K : ∀ i, Subgroup (I i))

abbrev Adeles := Πʳ i, [I i, K i]

/-- Adeles supported on the indicated places. -/
def slice (S : Set ι) : Subgroup (Adeles K) where
  carrier := {x | ∀ i ∉ S, x i = 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro x y hx hy i hi
    change x i * y i = 1
    rw [hx i hi, hy i hi, one_mul]
  inv_mem' := by
    intro x hx i hi
    change (x i)⁻¹ = 1
    rw [hx i hi, inv_one]

/-- Adeles whose components belong to the given family of subgroups. -/
def localSubgroups (G : ∀ i, Subgroup (I i)) : Subgroup (Adeles K) where
  carrier := {x | ∀ i, x i ∈ G i}
  one_mem' := fun i => (G i).one_mem
  mul_mem' := fun hx hy i => (G i).mul_mem (hx i) (hy i)
  inv_mem' := fun hx i => (G i).inv_mem (hx i)

/-- The full integral product outside a set of places. -/
def integral (S : Set ι) := slice K Sᶜ ⊓ localSubgroups K K

/-- The dense product in (2), viewed in the ambient restricted product. -/
def approximants (G : ∀ i, Subgroup (I i)) (D : Subgroup (Adeles K)) (S : Set ι) :
    Set (Adeles K) :=
  {x | ∃ d ∈ D, ∃ a ∈ slice K S ⊓ localSubgroups K G,
    ∃ b ∈ integral K S ⊓ localSubgroups K G, x = d * a * b}

end DescentGeneration

open DescentGeneration

/-- From (2) for the connected group and (3) outside `V`, recover the
openness and generation needed in the auxiliary character argument. -/
def DescentGenerationStatement : Prop :=
  ∀ {ι : Type u} {I : ι → Type v} [∀ i, Group (I i)]
    [∀ i, TopologicalSpace (I i)] [∀ i, IsTopologicalGroup (I i)]
    (K G : ∀ i, Subgroup (I i)) (V V' : Finset ι) (D M B Y : Subgroup (Adeles K)),
    V ⊆ V' → (∀ i ∉ V, IsOpen (K i : Set (I i))) →
    (∀ i ∉ V, ∀ a : I i, ∃ g ∈ G i, ∃ k ∈ K i, a = g * k) →
    (localSubgroups K G : Set (Adeles K)) ⊆ closure (approximants K G D ↑V') →
    D ≤ M → integral K ↑V ≤ M → slice K ↑V ≤ B →
    slice K ((V' : Set ι) \ V) ⊓ localSubgroups K G ≤ Y →
    IsOpen ((M ⊔ B : Subgroup (Adeles K)) : Set (Adeles K)) ∧
    M ⊔ B ⊔ Y = ⊤

end Langlands.Stabilization.Descent
