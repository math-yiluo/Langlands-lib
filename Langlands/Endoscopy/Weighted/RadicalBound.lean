import Langlands.Endoscopy.TwistedSpace
import Mathlib.Topology.Maps.Proper.Basic

/-! # Compact bounds for twisted conjugation along a contracting radical -/

noncomputable section
open Filter Topology

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w s

variable {G : Type u} [Group G] [TopologicalSpace G] {X : Type v} [TopologicalSpace X]
  {Y : Type w} [TopologicalSpace Y]

/-- A closed twisted parabolic chart in which one element fixes the Levi
space pointwise and contracts the radical by conjugation. -/
structure ContractingRadical (B : TwistedSpace G X) (ι : Y → X) (N : Subgroup G) (t : G) : Prop where
  closed : IsClosed (N : Set G)
  chart : IsClosedEmbedding (fun p : Y × N => B.left p.2.val (ι p.1))
  stable : ∀ y, ∀ n ∈ N, B.ad (ι y) n ∈ N
  fixed : ∀ y, t ∈ B.centralizer (ι y)
  normalizes : ∀ n ∈ N, t * n * t⁻¹ ∈ N
  contracts : ∀ C : Set G, IsCompact C → C ⊆ (N : Set G) → ∀ W ∈ 𝓝 (1 : G),
    ∀ᶠ r : ℕ in atTop, ∀ n ∈ C, t ^ r * n * (t ^ r)⁻¹ ∈ W

/-- At each point of the specified fiber, the identity is isolated in the
intersection of the stabilizer with the radical. -/
def IsolatedRadical {C : Type s} (B : TwistedSpace G X) (ι : Y → X) (N : Subgroup G)
    (π : Y → C) (c : C) : Prop :=
  ∀ y, π y = c → ∀ᶠ n in 𝓝 (1 : G), n ∈ N → n ∈ B.centralizer (ι y) → n = 1

/-- The displacement in the radical, uniform over a compact set of Levi points. -/
def DisplacementBoundStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] {X : Type v} [TopologicalSpace X] [T2Space X]
    {Y : Type w} [TopologicalSpace Y] {C : Type s} [TopologicalSpace C] [T2Space C]
    (B : TwistedSpace G X) (ι : Y → X) (N : Subgroup G) (t : G) (π : Y → C) (c : C),
    B.IsTopological → ContractingRadical B ι N t → Continuous π → IsolatedRadical B ι N π c →
    ∀ (L : Set Y) (T : Set G), IsCompact L → IsCompact T →
    ∃ U ∈ 𝓝 c, ∃ A : Set G, IsCompact A ∧
      ∀ y ∈ L, π y ∈ U → ∀ n ∈ N, n⁻¹ * B.ad (ι y) n ∈ T → n ∈ A

/-- For classes near `c`, both variables in the parabolic chart are bounded
when the twisted conjugate lies in a fixed compact set. -/
def ConjugationBoundStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] {X : Type v} [TopologicalSpace X] [T2Space X]
    {Y : Type w} [TopologicalSpace Y] {C : Type s} [TopologicalSpace C] [T2Space C]
    (B : TwistedSpace G X) (ι : Y → X) (N : Subgroup G) (t : G) (π : Y → C) (c : C),
    B.IsTopological → ContractingRadical B ι N t → Continuous π → IsolatedRadical B ι N π c →
    ∀ T : Set X, IsCompact T → ∃ U ∈ 𝓝 c, ∃ (L : Set Y) (A : Set G), IsCompact L ∧ IsCompact A ∧
      ∀ y, π y ∈ U → ∀ n ∈ N, B.conj n (ι y) ∈ T → y ∈ L ∧ n ∈ A

def RadicalBoundStatement : Prop :=
  DisplacementBoundStatement.{u,v,w,s} ∧ ConjugationBoundStatement.{u,v,w,s}

end Langlands.Endoscopy.Weighted.Unramified
