import Langlands.Stabilization.Local.SplittingFiniteness

/-! # Finiteness for elliptic twisted torus parameters -/

namespace Langlands.Stabilization.Local.EllipticFiniteness

open Endoscopy Endoscopy.Nonstandard WeilLocalization SplittingFiniteness
open Global ClassFieldTheory.Global

universe u i x y

/-- Vanishing of the simultaneous invariant cocharacters in the coroot span. -/
def Elliptic (D : BasedDatum) (θ : basedAutomorphisms D.datum D.base)
    {Γ : Type*} [Group Γ] (σ : Γ →* D.datum.Aut) : Prop :=
  ∀ t ∈ D.datum.corootSpan ℤ, (∀ g, (σ g).coweightEquiv t = t) →
    θ.val.coweightEquiv t = t → t = 0

/-- For an elliptic torus with finite order twist, bounded parameters form
a finite set, without any local finiteness assumption. -/
def Statement : Prop :=
  ∀ {c : FundamentalClass.ClassFamily.{u}} {F : Type u} [Field F] [NumberField F]
    {Ω : Type u} [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {h : FundamentalClass.Restriction c}
    (S : WeilMapSystem c F Ω h) (E : FiniteGaloisIntermediateField F Ω)
    (D : BasedDatum.{i,x,y}) (θ : basedAutomorphisms D.datum D.base), IsOfFinOrder θ.val →
    ∀ (σ : (E ≃ₐ[F] E) →* D.datum.Aut) (hσ : ∀ g, Commute (σ g) θ.val),
      Elliptic D θ σ →
      ∀ (V : Finset (FinitePlace F)) (a : (projection S E).ker →* dualCentre D),
        let X := bounded S E D θ σ hσ V a
        X.Finite

end Langlands.Stabilization.Local.EllipticFiniteness
