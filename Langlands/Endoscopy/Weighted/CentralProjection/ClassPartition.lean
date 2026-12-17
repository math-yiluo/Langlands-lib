import Langlands.Endoscopy.Weighted.CentralProjection.QuotientChart
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Rational classes and covering orbits -/

namespace Langlands.Endoscopy.Weighted.CentralProjection

open QuotientIntegration MulAction

universe u v w z i k

variable {G : Type u} {H : Type v} [Group G] [Group H]
variable {A : Type w} {B : Type z} [MulAction G A] [MulAction H B]
variable {I : Type i} {J : Type k}

/-- The classes for the Levi action on a specified subset, with one point per class. -/
structure ClassRepresentatives (M : Subgroup G) (X : Set A) (x : I → A) : Prop where
  cover : ∀ t, t ∈ X ↔ ∃ i : I, ∃ m ∈ M, m⁻¹ • x i = t
  unique : ∀ i k : I, ∀ m ∈ M, m • x i = x k → i = k

/-- A choice of ambient representative and Levi conjugator for each covering class. -/
structure ClassAssignment (M : Subgroup G) (f : B → A) (x : I → A) (y : J → B) where
  p : J → I
  a : J → M
  eqn : ∀ r, (a r : G)⁻¹ • x (p r) = f (y r)

/-- Generation by a subgroup of the Levi and elements lifting to the cover.
In the application these come from the torus and unipotent radicals. -/
def GeneratesModuloCover (j : H →* G) (M : Subgroup G) : Prop :=
  ∃ (T : Subgroup G) (U : Set G), T ≤ M ∧ U ⊆ j.range ∧
    Subgroup.closure ((T : Set G) ∪ U) = ⊤

/-- The index set of classes lying above one ambient class. -/
abbrev Fiber (p : J → I) (i : I) := {r : J // p r = i}

/-- The covering orbits on each actual stabilizer quotient are precisely the
fibres of the map on rational Levi classes. -/
def ClassPartitionStatement : Prop :=
  ∀ {G : Type u} {H : Type v} [Group G] [Group H]
    {A : Type w} {B : Type z} [MulAction G A] [MulAction H B]
    {I : Type i} {J : Type k} (j : H →* G) [j.range.Normal] (M : Subgroup G),
    GeneratesModuloCover j M →
    ∀ (f : B → A), Function.Injective f → (∀ h b, f (h • b) = j h • f b) →
    ∀ (X : Set A) (Y : Set B), f '' Y = X →
    ∀ (x : I → A) (y : J → B), ClassRepresentatives M X x →
      ClassRepresentatives (M.comap j) Y y → (∀ i, stabilizer G (x i) ≤ M) →
      Nonempty (ClassAssignment M f x y) ∧
      ∀ (D : ClassAssignment M f x y) (i : I),
        ∃ hs : ∀ r : Fiber D.p i,
          IsStabilizer j (stabilizer G (x i)) (stabilizer H (y r.val)) (D.a r.val),
          (∀ q : LeftQuotient (stabilizer G (x i)),
            ∃! r : Fiber D.p i, q ∈ Set.range (chart (hs r)))

end Langlands.Endoscopy.Weighted.CentralProjection
