import Langlands.Stabilization.Global.SimpleLevi

/-! # Rational conjugacy criteria for simple coordinate restrictions -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Endoscopy.SimultaneousTransfer

open scoped PointInstances

universe u v w
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Y : StableSpace F} {G : Type v} [Group G]

/-- The auxiliary projection preserves and reflects strong regularity on rational points. -/
def StableSpace.RegularProjection (Y : StableSpace F) : Prop :=
  ∀ x, Nonempty (RegularModel Y.φ x) ↔ Nonempty (RegularModel Y.θ (Y.E.project x))

/-- The multiplier is one on the common regular locus. -/
def Symmetry.Unweighted (c : Symmetry Y) : Prop :=
  ∀ p q : Regular Y.φ, c.I.paired Y.E Y.E p q → c.C.weight p.val q.val = 1

/-- A member induces conjugation by the indicated element of a larger group. -/
def Symmetries.Represents (B : Symmetries Y) (ρ : rationalPoints Y.H →* G) (d : G) : Prop :=
  ∃ c ∈ B.members, c.Unweighted ∧ ∀ x, ρ (c.I.map x) = d * ρ x * d⁻¹

/-- Conjugations in the larger group come from a symmetry followed by an inner action. -/
def Symmetries.Covers (B : Symmetries Y) (ρ : rationalPoints Y.H →* G) : Prop :=
  ∀ g : G, ∃ d : G, g * d⁻¹ ∈ ρ.range ∧ B.Represents ρ d

/-- Point conditions on the base groups, before lifting to auxiliary spaces.
The embedding can include a special orthogonal group in its full isometry group. -/
structure LocalFamily.RationalGeometry (Z : LocalFamily.{u,w} F) (e : Z.Ell)
    (ρ : rationalPoints (Z.upper e).H →* G) : Prop where
  faithful : Function.Injective ρ
  ordinary : ∀ x, rationalPoints.map (Z.upper e).θ.hom x = x
  central : ∀ z, (Z.upper e).S.χ z = 1
  top : (Z.upper e).RegularProjection
  covers : (Z.sym (Z.top e)).Covers ρ
  relevant : IsEmpty (Z.Irrelevant e)
  lower : ∀ s, (Z.Y (Z.pair e s)).RegularProjection
  repeated : ∀ s t (h : Z.pair e s = Z.pair e t) x,
    IsConj (ρ ((Z.targetLevi e t).W.down.chart.j x))
      (ρ ((Z.atPair e s (Z.pair e t) h).W.down.chart.j x))
  action : ∀ s, ∀ c ∈ (Z.sym (Z.pair e s)).members, c.Unweighted ∧ ∀ x,
    IsConj (ρ ((Z.targetLevi e s).W.down.chart.j x))
      (ρ ((Z.targetLevi e s).W.down.chart.j (c.I.map x)))

end Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Global
open Langlands.Endoscopy.SimultaneousTransfer
universe u v w

/-- From ordinary rational conjugacies to the regular-locus conditions,
with a criterion for coverage by one or two components. -/
def SimpleRationalStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type v} [Group G],
    (∀ (Y : StableSpace F) (B : Symmetries Y) (ρ : rationalPoints Y.H →* G),
      B.Represents ρ 1 → (Function.Surjective ρ ∨
        ∃ ε, B.Represents ρ ε ∧ ∀ g : G, g ∉ ρ.range → g * ε⁻¹ ∈ ρ.range) → B.Covers ρ) ∧
    ∀ (Z : LocalFamily.{u,w} F) (e : Z.Ell) (ρ : rationalPoints (Z.upper e).H →* G),
      Z.RationalGeometry e ρ → Z.SimpleGeometry e

end Langlands.Stabilization.Global
