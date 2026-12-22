import Langlands.Stabilization.Local.Weighted.IrrelevantCancellation

/-! # Coset cancellation and lifting characters of the norm quotient -/

namespace Langlands.Stabilization.Local.Weighted

universe u v p j n z w t r

/-- The lifting argument for (26) and cancellation in (10) of MW II.1.14. -/
def IrrelevantCancellationLaws : Prop :=
  (∀ (P : Type p) [Group P] (R : Type r) [CommGroup R] (T : Type t) [CommGroup T]
    (N : Type n) [CommGroup N] (q : R →* (N →* ℂˣ)) (ρ : P →* R)
    (d : R →* T) (M L : Subgroup T),
    Function.Surjective q → d.range ≤ (M ⊔ L) ⊔ q.ker.map d →
    (∀ x, d x ∈ M ⊔ L → ∃ y, ρ y = x) → Function.Surjective (q.comp ρ)) ∧
  ∀ (Z : Type z) [Group Z] [Fintype Z] (V : Type w) [AddCommGroup V] [Module ℂ V]
    (Y : Z → V), IrrelevantCoset.{u,v,p,j,n,z,w} Y → ∑ z, Y z = 0

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.IrrelevantCancellationLaws
