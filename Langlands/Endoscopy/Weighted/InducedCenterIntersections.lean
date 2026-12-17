import Langlands.Endoscopy.Weighted.DualCenterCoordinates
import Langlands.Endoscopy.Weighted.EndoscopicLifts

/-! # Intersections of centralizers with fixed dual centres -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo

/-- A complex dual group with ambient torus coordinates and its own pinned action. -/
structure PlacedDual (D : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] where
  datum : BasedDatum.{0,0,0}
  placement : DualPlacement D datum
  action : Γ →* basedAutomorphisms datum.datum datum.base

variable {D : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]

namespace PlacedDual
variable (A B : PlacedDual D Γ)

def center := A.placement.center

def fixed := A.placement.fixedCenter A.action

def torus := A.placement.onTorus.range

/-- The first embedding factors through the second as a morphism of group schemes. -/
def LiesIn : Prop :=
  ∃ f : complexDual A.datum ⟶ complexDual B.datum,
    f ≫ B.placement.inclusion = A.placement.inclusion

/-- The actions agree on points of the first centre belonging to the second torus. -/
def AgreesOnCenter : Prop :=
  ∀ (γ : Γ) (x : DualTorus A.datum) (y : DualTorus B.datum), x ∈ dualCentre A.datum →
    A.placement.onTorus x = B.placement.onTorus y →
    A.placement.onTorus (dualAction A.datum (A.action γ).val x) =
      B.placement.onTorus (dualAction B.datum (B.action γ).val y)

end PlacedDual

/-- Torus fixed by the twist, including all components. -/
def twistFixed (D : BasedDatum.{0,0,0}) (θ : basedAutomorphisms D.datum D.base) :
    Subgroup (DualTorus D) where
  carrier := {t | dualAction D θ.val t = t}
  one_mem' := map_one _
  mul_mem' h k := by simp only [Set.mem_ofPred_eq] at *; rw [map_mul, h, k]
  inv_mem' h := by simp only [Set.mem_ofPred_eq] at *; rw [map_inv, h]

/-- Induction inside the given placed groups. Every representative of the same
lift gives the prescribed neutral centralizer. -/
structure PlacedInduction (D : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ]
    (X : EndoscopicLifts (DualTorus D)) where
  G : PlacedDual D Γ
  M : PlacedDual D Γ
  M' : PlacedDual D Γ
  Gs : X.toLiftCoset.Lift → PlacedDual D Γ
  θ : basedAutomorphisms D.datum D.base
  levi : M.LiesIn G
  initial : M'.placement.IsInduced M.placement θ X.s
  induced : ∀ (q : X.toLiftCoset.Lift) (z : X.fixedM),
    QuotientGroup.mk (X.s * z.val) = q.val →
    (Gs q).placement.IsInduced G.placement θ (X.s * z.val)
  inducedLevi : ∀ q, M'.LiesIn (Gs q)
  fixG : X.fixedG = G.fixed ⊓ twistFixed D θ
  fixM : X.fixedM = M.fixed ⊓ twistFixed D θ
  fixM' : X.M' = M'.fixed
  fixGs : ∀ q, X.induced q = (Gs q).fixed

namespace PlacedInduction
variable {X : EndoscopicLifts (DualTorus D)} (P : PlacedInduction D Γ X)

/-- Torus and action identifications for the original twisted induction. -/
structure Twisted : Prop where
  ambient : P.G.torus = ⊤
  G : X.G = P.G.center
  M : X.M = P.M.center
  torusM : P.M'.torus = dualNeutral D (twistFixed D P.θ)
  torusG : ∀ q, (P.Gs q).torus = dualNeutral D (twistFixed D P.θ)
  actionM : P.M.AgreesOnCenter P.M'
  actionGM' : P.G.AgreesOnCenter P.M'
  actionG : ∀ q, P.G.AgreesOnCenter (P.Gs q)

end PlacedInduction

/-- Restriction of centrality to subgroups, and the three intersections on p. 168. -/
def InducedCenterIntersectionsStatement (D : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] : Prop :=
  (∀ A B : PlacedDual D Γ, B.LiesIn A → A.AgreesOnCenter B →
    A.center ⊓ B.fixed = A.fixed ⊓ B.torus) ∧
  ∀ (X : EndoscopicLifts (DualTorus D)) (P : PlacedInduction D Γ X), P.Twisted →
    let T := dualNeutral D (twistFixed D P.θ)
    X.M ⊓ X.M' = X.fixedM ⊓ T ∧ X.G ⊓ X.M' = X.fixedG ⊓ T ∧
      ∀ q, X.G ⊓ X.induced q = X.G ⊓ X.M'

end Langlands.Endoscopy.Weighted
