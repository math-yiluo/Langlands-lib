import Langlands.Stabilization.Local.Weighted.DescentDiagram

/-! # Descent for an individual relevant datum and for the stable integral -/

open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

universe a b c d h u v w

/-- The descent argument of MW II.1.14(i)–(ii) after identification of the
Levi terms. In the stable recursion the summand at the identity is unknown. -/
def IndividualDescentLaws : Prop :=
  ∀ (Λ : Type a) [Fintype Λ] (T : Type b) [Fintype T] (U : Λ → Type c) [∀ l, Fintype (U l)]
    (A : Type d) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    (H : Type h) [CommGroup H] (D : DescentDiagram Λ T U A H)
    (W : Type w) [Group W] [TopologicalSpace W] (R M G : Tests.{u,v}) (L : Λ → Tests.{u,v})
    (E : T → WeightedTransfer G W) (F : ∀ l, U l → WeightedTransfer (L l) W),
    D.Matches (C := L) E F →
    ∀ (S : ∀ t, Dist M →ₗ[ℂ] Dist (E t).target)
      (J : ∀ l i, Dist R →ₗ[ℂ] Dist (F l i).target)
      (p : M.Q →ₗ[ℂ] R.Q) (f : ∀ l, G.Q →ₗ[ℂ] (L l).Q) (δ : Dist R),
      let X := fun l i => (f l).dualMap ((F l i).transfer.dualMap (J l i δ))
      let Y := fun t => (E t).transfer.dualMap (S t (p.dualMap δ))
      let formula := endoscopicWeighted E D.m S (p.dualMap δ) =
        ∑ l, (descentD D.G D.R D.M (D.L l) : ℂ) •
          (f l).dualMap (endoscopicWeighted (F l) D.r (J l) δ)
      ((∀ t, D.ambientElliptic t → Y t = D.terms X t) → formula) ∧
      ∀ t₀ : T, D.ambientElliptic t₀ → D.m = 1 → D.ambientIndex t₀ = 1 →
        (∀ l, D.leviElliptic l (D.project l t₀)) →
        (∀ t, t ≠ t₀ → D.ambientElliptic t → Y t = D.terms X t) →
        (formula ↔ Y t₀ = ∑ l, D.e t₀ l • X l (D.project l t₀))

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.IndividualDescentLaws
