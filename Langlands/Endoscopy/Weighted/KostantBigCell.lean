import Langlands.Ngo.KostantSection
import Langlands.Ngo.ToralCentralizer
import Langlands.GroupScheme.Reductive.SplitBorelCell

/-! # Normalized transport to the Kostant slice over a splitting field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

/-- A regular Cartan point with its character coordinates. -/
structure RegularCartan where
  ξ : lieKernel p.torus.toGrp k
  x : toralAlgebra k (characterLattice p.torus) →ₐ[k] k
  tangent : IsToralTangent ξ x
  regular (i : p.rootIndex) : x (toralLinear k (p.rootDatum.root i)) ≠ 0

/-- Image in the ambient Lie algebra. -/
def RegularCartan.vector {p : SplitPinning G} (z : RegularCartan p) :=
  toralVector p z.ξ

/-- Evaluation of a root differential as a unit. -/
def RegularCartan.value {p : SplitPinning G} (z : RegularCartan p) (i : p.rootIndex) : kˣ :=
  Units.mk0 _ (z.regular i)

/-- Positive unipotent points for the given pinning. -/
def kostantUPlus : Subgroup (Lie.AffinePoints G k) :=
  (Dynamic.unipotent p.positiveGm).carrier _

/-- Negative unipotent points for the given pinning. -/
def kostantUMinus : Subgroup (Lie.AffinePoints G k) :=
  (Dynamic.unipotent (Dynamic.oppositeCocharacter p.positiveGm)).carrier _

/-- A transporter with trivial torus coordinate in the ordered big cell. -/
def IsNormalizedKostantLift (H Y : Additive (lieKernel G k))
    (g : Lie.AffinePoints G k) : Prop :=
  adjoint G k g H = Y ∧
    ∃ u ∈ kostantUPlus p, ∃ v ∈ kostantUMinus p, g = u * v

/-- The point `Y` lies in the slice and has the same characteristic as `H`. -/
def IsKostantValue (H Y : Additive (lieKernel G k)) : Prop :=
  InKostantSlice p Y ∧
    ∃ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ ∧
      Lie.vectorPoints G k H ≫ χ = Lie.vectorPoints G k Y ≫ χ

/-- The two unipotent steps through `H + principalMinus p`, and uniqueness
among all transporters with trivial torus coordinate. -/
def KostantBigCellStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ z : RegularCartan p,
      let H := z.vector
      (∃ v ∈ kostantUMinus p, adjoint G k v H = H + principalMinus p) ∧
      ∀ Y : Additive (lieKernel G k), IsKostantValue p H Y →
        (∃ u ∈ kostantUPlus p, adjoint G k u (H + principalMinus p) = Y) ∧
        ∃! g, IsNormalizedKostantLift p H Y g

end Langlands.Endoscopy.Weighted
