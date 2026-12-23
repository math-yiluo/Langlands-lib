import Langlands.Stabilization.Local.TwistedTerms
import Langlands.Endoscopy.Nonstandard.AnnihilatorIndex

/-! # The norm image in a quotient of a dual torus -/

noncomputable section
namespace Langlands.Stabilization.Local.FixedNorm

open Endoscopy Endoscopy.Nonstandard TwistedTerms

universe u

variable {Γ : Type u} [Group Γ] {D : BasedDatum.{0,0,0}}

/-- Points fixed by the given action on the quotient torus. -/
def fixed (σ : Γ →* D.datum.Aut) (N : Subgroup (DualTorus D)) [N.Normal]
    (hN : ∀ g, N ≤ N.comap (dualAction D (σ g)).toMonoidHom) : Set (DualTorus D ⧸ N) :=
  {x | ∀ g, quotientAction D σ N hN g x = x}

/-- The product over the finite acting group, before projection. -/
def product [Fintype Γ] (σ : Γ →* D.datum.Aut) (t : DualTorus D) : DualTorus D :=
  ∏ g : Γ, dualAction D (σ g) t

/-- For any invariant subgroup cut out by lattice equations, the norm
projects onto the identity component of the fixed points of the quotient. -/
def Statement : Prop :=
  ∀ {Γ : Type u} [Group Γ] [Fintype Γ] {D : BasedDatum.{0,0,0}}
    (σ : Γ →* D.datum.Aut) (N : Subgroup (DualTorus D)) [N.Normal]
    (hN : ∀ g, N ≤ N.comap (dualAction D (σ g)).toMonoidHom)
    (A : AddSubgroup D.Y), N = latticeAnnihilator A →
    connectedComponentIn (fixed σ N hN) 1 =
      Set.range (fun t => QuotientGroup.mk' N (product σ t))

end Langlands.Stabilization.Local.FixedNorm
