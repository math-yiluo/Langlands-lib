import Langlands.Stabilization.Local.Weighted.WeightedGerm

/-! # Existence criterion and uniqueness for weighted germ expansions -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

universe u v w x

namespace Langlands.Stabilization.Local.Weighted

/-- Linear extraction in MW II.2.3 and II.2.6 and the equisingular vanishing
step of II.2.3(1), with the local test representation of II.1.7(4) explicit. -/
def WeightedGermLaws : Prop :=
  ∀ (A B : Tests.{u,v}) (F : Filter (Dist A)) (Y : Type w) [TopologicalSpace Y]
    (p : B.Index → Y) (C : Set Y), C.Finite →
    ∀ (I P : Dist A →ₗ[ℂ] Dist B),
      (WeightedLocality A B F p C I P ↔ ∃ g, WeightedExpansion A B F p C I P g) ∧
      (WeightedLocality A B F p C I P →
        WeightedExpansion A B F p C I P (weightedProjection A B p C I P)) ∧
      (∀ [FiniteDimensional ℂ (LocalTests B (regularNear B p C))]
        (g : Dist A →ₗ[ℂ] Dist B), WeightedExpansion A B F p C I P g →
        (⇑g : Germ F (Dist B)) = weightedShalika A B F p C I P) ∧
      (∀ (ι : Type x) [Fintype ι] (T : ι → Tests.{u,v}) (J : ∀ l, Dist (T l) →ₗ[ℂ] Dist B)
        (h h' : ∀ l, Dist A →ₗ[ℂ] Dist (T l)),
        (∀ l, h l =ᶠ[F] h' l) →
        weightedShalika A B F p C I (properLeviTerms A B T J h) =
          weightedShalika A B F p C I (properLeviTerms A B T J h')) ∧
      ∀ [FiniteDimensional ℂ (LocalTests B (regularNear B p C))]
        (Z : Type w) [TopologicalSpace Z] (q : A.Index → Z) (D : Set Z),
        D.Finite → F ≤ nearClasses A q D →
        (∀ f : B.Q, ∃ f' : A.Q, ∀ᶠ γ in nearClasses A q D, I γ f = γ f') →
        (∃ g₀, ShalikaRepresentative A q D g₀ ∧ P =ᶠ[F] I.comp g₀) →
        WeightedExpansion A B F p C I P 0 ∧ weightedShalika A B F p C I P = 0

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.WeightedGermLaws
