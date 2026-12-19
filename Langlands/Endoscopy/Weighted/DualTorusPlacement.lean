import Langlands.Endoscopy.Weighted.DualCenterCoordinates

/-! # Common dual tori for semisimple centralizers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo

/-- Closed embedding of the dual torus, specified on characters. -/
structure DualTorusPlacement (D H : BasedDatum.{0,0,0}) where
  characters : D.Y →+ H.Y
  onto : Function.Surjective characters

variable {D H : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]

/-- Forget the group embedding and retain its torus coordinates. -/
def DualPlacement.toTorusPlacement (i : DualPlacement D H) : DualTorusPlacement D H :=
  ⟨i.characters, i.onto⟩

namespace DualTorusPlacement
variable (i : DualTorusPlacement D H)

def onTorus : DualTorus H →* DualTorus D := dualProjection i.characters

def center : Subgroup (DualTorus D) := (dualCentre H).map i.onTorus

def fixedCenter {Δ : Type*} [Group Δ] (ρ : Δ →* basedAutomorphisms H.datum H.base) :
    Subgroup (DualTorus D) := (LocalDuality.pinnedFixedCentre H ρ).map i.onTorus

end DualTorusPlacement

/-- A dual group whose maximal torus has been put in the common coordinates. -/
structure TorusPlacedDual (D : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] where
  datum : BasedDatum.{0,0,0}
  placement : DualTorusPlacement D datum
  action : Γ →* basedAutomorphisms datum.datum datum.base

namespace TorusPlacedDual
variable (A B : TorusPlacedDual D Γ)

def fixed := A.placement.fixedCenter A.action

/-- The map of torus character lattices carries the coroots of `B` into those
of `A`. The actions agree modulo the integral coroot lattice of `A`. -/
def CorootSubsystem : Prop :=
  ∃ u : B.datum.Y ≃+ A.datum.Y,
    (∀ y, u (B.placement.characters y) = A.placement.characters y) ∧
    (∀ b, u (B.datum.datum.coroot b) ∈ Set.range A.datum.datum.coroot) ∧
    ∀ γ y, u ((B.action γ).val.coweightEquiv.symm y) -
      (A.action γ).val.coweightEquiv.symm (u y) ∈ A.datum.datum.corootSpan ℤ

end TorusPlacedDual

/-- Contravariance of fixed dual centres under coroot inclusions in a common torus. -/
def DualTorusPlacementStatement (D : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] : Prop :=
  ∀ A B : TorusPlacedDual D Γ, A.CorootSubsystem B → A.fixed ≤ B.fixed

end Langlands.Endoscopy.Weighted
