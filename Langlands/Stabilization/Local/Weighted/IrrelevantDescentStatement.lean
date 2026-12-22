import Langlands.Stabilization.Local.Weighted.IrrelevantCancellation

/-! # Vanishing by descent to cosets at an irrelevant Levi -/

open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

universe a b d z u v w p j n

/-- The summation and dimension induction of MW II.1.14(iii). `I k` is the
space induced from irrelevant Levi subgroups of dimension `k`, and `B k`
contains the generators left after reduction to cases (7) and (8). -/
def IrrelevantDescentLaws : Prop :=
  ∀ (T : Type b) [Fintype T] (W : Type w) [Group W] [TopologicalSpace W]
    (M G : Tests.{u,v}) (E : T → WeightedTransfer G W) (m : ℕ)
    (S : ∀ t, Dist M →ₗ[ℂ] Dist (E t).target)
    (I : ℕ → Submodule ℂ (Dist M)) (B : ℕ → Set (Dist M)),
    (∀ k, I k ≤ (⨆ r < k, I r) ⊔ Submodule.span ℂ (B k)) →
    (∀ k, ∀ x ∈ B k, ∃ (Λ : Type a) (_ : Fintype Λ) (c : Λ → T → ℂ) (X : Λ → T → Dist G),
      (∀ t, endoscopicFactor (E t).datum.IsElliptic m (matrixCenterIndex (E t).datum) •
        (E t).transfer.dualMap (S t x) = ∑ l, c l t • X l t) ∧
      ∀ l, ∃ (D : Type d) (_ : Fintype D) (Z : D → Type z) (_ : ∀ i, Group (Z i))
        (_ : ∀ i, Fintype (Z i)) (e : (Σ i, Z i) ≃ T),
        ∀ i, (∀ z, c l (e ⟨i, z⟩) = c l (e ⟨i, 1⟩)) ∧
          (c l (e ⟨i, 1⟩) = 0 ∨ (∀ z, X l (e ⟨i, z⟩) = 0) ∨
            IrrelevantCoset.{u,v,p,j,n,z,_} (fun z : Z i => X l (e ⟨i, z⟩)))) →
    (⨆ k, I k) ≤ LinearMap.ker (endoscopicWeighted E m S)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.IrrelevantDescentLaws
