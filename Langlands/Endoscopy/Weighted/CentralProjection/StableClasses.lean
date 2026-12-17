import Langlands.Endoscopy.Weighted.CentralProjection.ClassPartition
import Langlands.Endoscopy.Weighted.LieIntegral

/-! # Rational classes under a central map of geometric Levi orbits -/

namespace Langlands.Endoscopy.Weighted.CentralProjection

open MulAction StableOrbit TwistedConjugacy

universe u v w i j k l m n t

/-- Geometric Levi action on the ambient Lie algebra, with rational points
identified with the given rational action. -/
structure StableModel (Γ : Type u) [Group Γ] {G : Type v} [Group G]
    (M : Subgroup G) (A : Type w) [MulAction G A] where
  L : Type i
  X : Type j
  [groupL : Group L]
  [galoisL : MulDistribMulAction Γ L]
  [galoisX : MulAction Γ X]
  [action : MulAction L X]
  rational : fixedGroup Γ L ≃* M
  extend : A ≃ fixedPoints Γ X
  act : ∀ (l : fixedGroup Γ L) (a : A),
    (extend ((rational l).val • a)).val = l.val • (extend a).val
  x : fixedPoints Γ X
  points : LieClassPoints L x

attribute [instance] StableModel.groupL StableModel.galoisL StableModel.galoisX StableModel.action

namespace StableModel

variable {Γ G A H B : Type*} [Group Γ] [Group G] [MulAction G A] {M : Subgroup G}
  [Group H] [MulAction H B] {N : Subgroup H} (C : StableModel Γ M A)

abbrev Classes := RationalClasses C.L C.x

def point : C.Classes → A := C.points.point C.extend.symm

def locus : Set A := {a | (C.extend a).val ∈ orbit C.L C.x.val}

/-- The geometric centralizer at the initial point lies in the Levi.
The two action identities compare the ambient actions with that on `C.X`. -/
structure Regular where
  D : Type t
  [groupD : Group D]
  [actionD : MulAction D C.X]
  levi : C.L →* D
  ambient : G →* D
  mem : ∀ g, ambient g ∈ levi.range → g ∈ M
  actLevi : ∀ m, ∀ x : C.X, levi m • x = m • x
  actAmbient : ∀ g a, ambient g • (C.extend a).val = (C.extend (g • a)).val
  centralizer : stabilizer D C.x.val ≤ levi.range

/-- Geometric central multiplication on the groups, and a compatible
injective equivariant map on Lie algebra points. -/
structure Projection (E : StableModel Γ N B) (f : B → A) where
  hom : E.L →* C.L
  factor : ∀ l : C.L, ∃ z : C.L, ∃ r : E.L, (∀ x : C.X, z • x = x) ∧ l = z * hom r
  geom : E.X → C.X
  inj : Function.Injective geom
  equivariant : ∀ r y, geom (r • y) = hom r • geom y
  descends : ∀ σ : Γ, ∀ y, geom (σ • y) = σ • geom y
  rational : ∀ b, geom (E.extend b).val = (C.extend (f b)).val
  base : geom E.x.val = C.x.val

end StableModel

/-- The rational class representatives for the weighted sum, regularity
along the entire orbit, and equality of the two rational loci by descent. -/
def StableClassesStatement : Prop :=
  ∀ {Γ : Type u} [Group Γ] {G : Type v} [Group G] {A : Type w} [MulAction G A]
    {M : Subgroup G} (C : StableModel.{u,v,w,i,j} Γ M A),
    ClassRepresentatives M C.locus C.point ∧
    (C.Regular.{t} → ∀ c, stabilizer G (C.point c) ≤ M) ∧
    ∀ {H : Type k} [Group H] {B : Type l} [MulAction H B] {N : Subgroup H}
      (E : StableModel.{u,k,l,m,n} Γ N B) (f : B → A),
      C.Projection E f → Function.Injective f ∧ f '' E.locus = C.locus

end Langlands.Endoscopy.Weighted.CentralProjection
