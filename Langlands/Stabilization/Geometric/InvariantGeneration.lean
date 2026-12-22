import Langlands.Stabilization.Geometric.InvariantLevel
import Langlands.Stabilization.Geometric.OrbitalSupport

/-! # Invariant generation from the ordinary coefficient formula -/

noncomputable section

open Langlands.Global Filter

universe u v w r

namespace Langlands.Stabilization.Geometric

/-- From the coordinatewise invariant expansion to a simultaneous expansion
on each part. Only the ordinary orbital domain is required to be finite
in a given part. The unramified rows are the elliptic sums at `S`. -/
def InvariantGenerationStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} (L : OrbitalLevis A)
    (W : L.WeylOrders),
    (∀ i, (L.levi i).RestrictionLaws) →
    (∀ {S} (Y : L.Level S) p,
      {j | (⟨p, j⟩ : A.D.Γ) ∈ L.Γ}.Finite →
      (Y.full.EllipticInputs ∧ ∀ i, (Y.sub i).EllipticInputs) →
      (Function.support fun j => Y.fullRow ⟨p, j⟩).Finite ∧
      (∀ i, (Function.support (Y.induced i p)).Finite) ∧
      Y.block W p ∈ Submodule.span ℂ (L.ordinaryGenerators p) ∧
      ∀ j, (A.D.A p).repr (Y.block W p) j = Y.fullRow ⟨p, j⟩ + Y.properRow W ⟨p, j⟩) ∧
    ∀ X : ∀ S, A.V ⊆ S → L.Level S,
    (∀ p, {j | (⟨p, j⟩ : A.D.Γ) ∈ L.Γ}.Finite) →
    (∀ᶠ S in atTop, ∀ h : A.V ⊆ S, (X S h).full.EllipticInputs ∧
      ∀ i, ((X S h).sub i).EllipticInputs) →
    OrbitalLevis.InvariantFormula W X →
    (∀ γ, A.C.a γ ≠ 0 → γ ∈ L.Γ) ∧ L.InvariantGenerated ∧
    ∀ p, ∀ᶠ S in atTop, ∀ h : A.V ⊆ S,
      A.C.invariantBlocks .orbital p = (X S h).block W p

end Langlands.Stabilization.Geometric
