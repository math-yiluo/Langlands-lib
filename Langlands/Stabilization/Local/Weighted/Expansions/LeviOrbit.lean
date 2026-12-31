import Langlands.Stabilization.Local.Weighted.Expansions.CyclicOrbit
import Mathlib.GroupTheory.GroupAction.ConjAct

/-! # Cyclic ordering of the constituents on the smaller Levi -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

open CyclicOrbit

universe u v

/-- The number of constituents is the first return time under conjugation.
This includes restriction past the scalar center and the coordinate formula
for every power of a representative of the generator. -/
def LeviOrbitStatement : Prop :=
  ∀ {H : Type u} [Group H] [TopologicalSpace H] (G : Subgroup H) [G.Normal]
    [(G ⊔ Subgroup.center H).FiniteIndex] (δ : H),
    (∀ x : H, ∃ n : ℕ, x * (δ ^ n)⁻¹ ∈ G ⊔ Subgroup.center H) →
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V),
    IsAdmissible ρ → ρ.IsIrreducible →
    ∃ (C : Decomposition (ρ.comp G.subtype)) (σ : Equiv.Perm (Fin C.m)),
      0 < C.m ∧ C.m ∣ (G ⊔ Subgroup.center H).index ∧
      (∀ j, Function.Bijective (fun n : Fin C.m => (σ ^ n.val) j)) ∧
      (∀ n : ℕ, C.Transports
        (LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.asGroupHom (δ ^ n))) (σ ^ n)) ∧
      (∀ (j k : Fin C.m) (n : ℕ), (σ ^ n) j = k ↔
        Nonempty (Representation.Equiv (C.rep j)
          ((C.rep k).comp (MulAut.conjNormal (H := G) (δ ^ n)).toMonoidHom))) ∧
      ∀ (j : Fin C.m) (n : ℕ), C.m ∣ n ↔
        Nonempty (Representation.Equiv (C.rep j)
          ((C.rep j).comp (MulAut.conjNormal (H := G) (δ ^ n)).toMonoidHom))

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.LeviOrbitStatement
