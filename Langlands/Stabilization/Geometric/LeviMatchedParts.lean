import Langlands.Stabilization.Geometric.UnipotentInduction

/-! # Stable semisimple parts and pullback under a Levi embedding -/

open Langlands.Global

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

/-- A source part has at most one matching target part, and the identity
parts match. A linear map on tests admits a unique adjoint supported on
matching parts precisely when each nonzero pullback of a basis element
lies in a matching distribution space. -/
def LeviMatchedPartsStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    (I : LeviInduction A),
    (∀ p q q', I.MatchesParts p q → I.MatchesParts p q' → q = q') ∧
    (∀ p q, I.M.ζ.IsUnipotentPart I.M.V p → A.ζ.IsUnipotentPart A.V q → I.MatchesParts p q) ∧
    ∀ C : A.T.space →ₗ[ℂ] I.M.T.space,
      (∀ e, (I.M.D.invariant e).comp C ≠ 0 →
        ∃ q, I.MatchesParts e.1 q ∧ (I.M.D.invariant e).comp C ∈ A.D.U q) ↔
      ∃! d : I.M.D.Γ → ∀ q, A.D.U q,
        (∀ e, {q | d e q ≠ 0}.Finite) ∧
        (∀ e q, d e q ≠ 0 → I.MatchesParts e.1 q) ∧
        ∀ f e, (∑ᶠ q, (d e q).val f) = I.M.D.invariant e (C f)

end Langlands.Stabilization.Geometric
