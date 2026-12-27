import Langlands.Endoscopy.MW.PinnedTwist
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.IsCommutative

/-! # The twisted centre at a pinning -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer

universe u

namespace CentralFibre
variable {X : Type u} [Group X] (θ P : MulAut X)

/-- Elements with prescribed adjoint action in the chart of `θ`. -/
abbrev Fibre := {x : X // ∀ g, x * θ g = P g * x}

open scoped IsMulCommutative in
/-- The homomorphism `1 - θ` on the centre. -/
def difference : Subgroup.center X →* Subgroup.center X where
  toFun z := z / Subgroup.centerCongr θ z
  map_one' := by rw [map_one, div_one]
  map_mul' x y := by
    rw [map_mul]
    exact (div_mul_div_comm x (Subgroup.centerCongr θ x) y (Subgroup.centerCongr θ y)).symm

abbrev Coinvariants := Subgroup.center X ⧸ (difference θ).range

/-- Conjugacy under the centre of the acting group. -/
def Related (x y : Fibre θ P) : Prop :=
  ∃ z : Subgroup.center X, z.val * x.val * (θ z.val)⁻¹ = y.val

abbrev Classes := Quot (Related θ P)

variable {θ P}

def classOf (x : Fibre θ P) : Classes θ P := Quot.mk _ x

/-- The lifted pinned automorphism on geometric points. -/
def pinned {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) (α : G ≅ G) : MulAut (rationalPoints G) :=
  rationalPoints.mapEquiv (p.basedRootDatumAutLift (pinningProjection p (Aut.of α))).asIso

end CentralFibre

open CentralFibre

/-- The actual elements preserving a pinning and both simply transitive
actions before and after central conjugacy. -/
def CentralFibreStatement : Prop :=
  (∀ {k : Type u} [Field k] [IsAlgClosed k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (p : SplitPinning G) (α : G ≅ G),
    Nonempty (Fibre (rationalPoints.mapEquiv α) (pinned p α)) ∧
    ∀ x : rationalPoints G, (∀ g, x * rationalPoints.mapEquiv α g = pinned p α g * x) ↔
      ∃ a : p.Iso p, a.groupIso = adjointAt α x) ∧
  ∀ {X : Type u} [Group X] (θ P : MulAut X), Nonempty (Fibre θ P) →
    (∀ x y : Fibre θ P, classOf x = classOf y ↔ Related θ P x y) ∧
    ∃ (B : TwistedSpace (Subgroup.center X) (Fibre θ P))
      (C : TwistedSpace (Coinvariants θ) (Classes θ P)),
      ∀ (z : Subgroup.center X) (x : Fibre θ P),
        (B.left z x).val = z.val * x.val ∧ (B.right x z).val = x.val * θ z.val ∧
        C.left z (classOf x) = classOf (B.left z x) ∧
        C.right (classOf x) z = classOf (B.right x z) ∧
        C.left z (classOf x) = C.right (classOf x) z

end Langlands.Endoscopy.MW
