import Langlands.Endoscopy.Weighted.PinnedEllipticDescent
import Langlands.Endoscopy.Weighted.TwistedLeviModel

/-! # Fixed dual centres for a twisted hyperspecial space in good position -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj

universe u v
variable {k Γ : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [Group Γ] [Finite Γ]
  {D : BasedDatum.{0,0,0}} {π : UnramifiedQuotient k Γ}

/-- A cocharacter viewed as a group morphism into the pinned group. -/
def UnramifiedPinning.oneParameter {ρ : StarAction Γ D} (a : UnramifiedPinning π D ρ) :
    D.Y → ((Gm (Spec (CommRingCat.of (SeparableClosure k)))).toGrp ⟶
      (GroupScheme.baseChange (algebraBaseMap k (SeparableClosure k))).obj a.pinned.group) := by
  cases a with
  | ofPin d _ _ => exact fun y => CommGroupScheme.groupHom y ≫ d.pin.toSplitPinning.inclusion

local instance modelTopology (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffine G.X.left] : TopologicalSpace (rationalPoints G) := rationalPointTopology k G.X

namespace EllipticRootFamily.Pinnings
variable {K B : BasedDatum.{0,0,0}}
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : EllipticRootBase D K B Γ E} {F : EllipticRootFamily S} (p : F.Pinnings π)

def cocharG (y : D.Y) : (Gm (Spec (CommRingCat.of (SeparableClosure k)))).toGrp ⟶
    (GroupScheme.baseChange (algebraBaseMap k (SeparableClosure k))).obj p.twisted.G.pinned.group :=
  UnramifiedPinning.oneParameter (π := π) (D := S.P.G.datum)
    (ρ := S.P.G.action) p.twisted.G (S.P.G.placement.characters y)

def cocharM (y : D.Y) : (Gm (Spec (CommRingCat.of (SeparableClosure k)))).toGrp ⟶
    (GroupScheme.baseChange (algebraBaseMap k (SeparableClosure k))).obj p.twisted.M.pinned.group :=
  UnramifiedPinning.oneParameter (π := π) (D := S.P.M.datum)
    (ρ := S.P.M.action) p.twisted.M (S.P.M.placement.characters y)

/-- Compatibility with the cocharacters of the original Levi and the
finite order pinned correction of the hyperspecial origin. -/
structure Hyperspecial (X : Type v) where
  space : TwistedSpace (rationalPoints p.twisted.G.pinned.group) X
  unit : TwistedUnit space
  m : p.twisted.M.pinned.group ⟶ p.twisted.G.pinned.group
  model : TwistedLeviModel space unit m
  levi : ∀ y, p.cocharM y ≫ (GroupScheme.baseChange (algebraBaseMap k (SeparableClosure k))).map m =
    p.cocharG y
  twist : ∀ y, p.cocharG y ≫ (GroupScheme.baseChange (algebraBaseMap k (SeparableClosure k))).map
    model.pinning.θ.asIso.hom = p.cocharG (diagramTwist (D := D) S.P.θ.val y)

namespace Hyperspecial
variable {p} {X : Type v} (H : p.Hyperspecial X)

/-- Test the character on pairs of Levi cocharacters carried to one another
by the corrected hyperspecial action in the ambient group. -/
def Invariant (t : DualTorus D) : Prop :=
  let b := GroupScheme.baseChange (algebraBaseMap k (SeparableClosure k))
  ∀ y z, (p.cocharM y ≫ b.map H.m) ≫ b.map H.model.pinning.θ.asIso.hom =
    p.cocharM z ≫ b.map H.m → t (.ofAdd y) = t (.ofAdd z)

end Hyperspecial
end EllipticRootFamily.Pinnings

/-- Specialization to the twisted local space, including the twisted fixed
centres in terms of the action on the original Levi cocharacters. -/
def TwistedEllipticDescentStatement (k Γ : Type) [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Group Γ] [Finite Γ]
    (D K B : BasedDatum.{0,0,0}) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Type v) : Prop :=
  ∀ (π : UnramifiedQuotient k Γ) (S : EllipticRootBase D K B Γ E) (F : EllipticRootFamily S)
    (p : F.Pinnings π) (H : p.Hyperspecial X) (Q : ∀ x, p.CoverAt x),
    EllipticRootFamily.Pinnings.Adapted Q →
    Nonempty (EllipticRootFamily.Pinnings.Descent Q) ∧ Function.Injective p.cocharG ∧
    (∀ t, t ∈ twistFixed D S.P.θ ↔ H.Invariant t) ∧
    (∀ t, t ∈ S.X.fixedG ↔ t ∈ S.P.G.onTorusData.absolute p.twisted.G ∧ H.Invariant t) ∧
    (∀ t, t ∈ S.X.fixedM ↔ t ∈ S.P.M.onTorusData.absolute p.twisted.M ∧ H.Invariant t)

end Langlands.Endoscopy.Weighted
