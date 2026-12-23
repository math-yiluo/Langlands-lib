import Langlands.Stabilization.Descent.DescentSelection

/-! # Central representatives of selected descent classes -/

namespace Langlands.Stabilization.Descent

open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit Endoscopy.LocalDuality DescentInclusion

universe u v

/-- Centralize the boundary of a selected representative using the
local-global principle for the adjoint group in VII.7.3(1). -/
def DescentCentralLiftStatement : Prop :=
  ∀ (Γ I G : Type u) [Group Γ] [TopologicalSpace Γ] [Group I] [Group G]
    [MulDistribMulAction Γ I] [MulDistribMulAction Γ G] (D : DescentInclusion Γ I G)
    (W : Type v) (Δ J H : W → Type u) [∀ v, Group (Δ v)] [∀ v, TopologicalSpace (Δ v)]
    [∀ v, Group (J v)] [∀ v, Group (H v)] [∀ v, MulDistribMulAction (Δ v) (J v)]
    [∀ v, MulDistribMulAction (Δ v) (H v)] (E : ∀ v, DescentInclusion (Δ v) (J v) (H v))
    (r : ∀ v, D.Localization (E v)) (K : ∀ v, Set (E v).Y)
    (Z A : Type u) [CommGroup Z] [Group A] [MulDistribMulAction Γ Z] [MulDistribMulAction Γ A]
    (j : Z →* I) (hj : ∀ (σ : Γ) (z : Z), j (σ • z) = σ • j z)
    (p : I →* A) (_hp : ∀ (σ : Γ) (i : I), p (σ • i) = σ • p i),
    Function.Injective j → Function.Surjective p → p.ker = j.range →
    j.range ≤ Subgroup.center I →
    ∀ (B : W → Type u) [∀ v, Group (B v)] [∀ v, MulDistribMulAction (Δ v) (B v)]
      (q : ∀ v, J v →* B v) (l : ∀ v, A →* B v)
      (hl : ∀ v (σ : Δ v) (x : A), l v ((r v).ρ σ • x) = σ • l v x),
    (∀ v (σ : Δ v) (i : J v), q v (σ • i) = σ • q v i) →
    (∀ v i, q v ((r v).i i) = l v (p i)) →
    (∀ v, ∀ k ∈ K v, ∀ σ, q v (((E v).cocycle k).val σ) = 1) →
    (∀ x : LocallyConstantH1 Γ A,
      (∀ v, (restrictClass (r v).ρ (r v).continuous (l v) (hl v) x).val =
        neutral (Δ v) (B v)) → x.val = neutral Γ A) →
    let S := {y : D.Y | ∀ v, (r v).meets (K v) y}
    (∀ y ∈ S, ∃ (a : I) (w : D.Y), w.val = D.j a * y.val ∧ w ∈ S ∧
      D.doubleClass w = D.doubleClass y ∧
      (∀ σ, (D.cocycle w).val σ ∈ Subgroup.center I) ∧
      (∀ (σ : Γ) (i : I), σ • (w.val⁻¹ * D.j i * w.val) =
        w.val⁻¹ * D.j (σ • i) * w.val) ∧
      ∃ z : Cocycle Γ Z, IsLocallyConstant z.val ∧
        ∀ σ, j (z.val σ) = (D.cocycle w).val σ) ∧
    D.invClass '' S ⊆ Set.range (mapContinuousH1 j hj)

end Langlands.Stabilization.Descent
