import Langlands.Endoscopy.TwistedSpace
import Langlands.Covering.KazhdanPatterson.KPIntegralJordanDecomposition

/-! # Topological Jordan decomposition in a twisted space of points -/

namespace Langlands.Endoscopy.Weighted

open Filter Topology

universe u v w

variable {G : Type u} {X : Type v} {H : Type w} [Group G] [Group H]

/-- A point of the twisted space is represented in an overgroup compatibly with both
translations. The embedding of ordinary points has closed image. -/
structure TwistedRealization [TopologicalSpace G] [TopologicalSpace H]
    (B : TwistedSpace G X) (i : G →* H) (j : X → H) : Prop where
  embedding : IsClosedEmbedding i
  left : ∀ g δ, j (B.left g δ) = i g * j δ
  right : ∀ δ g, j (B.right δ g) = j δ * i g

/-- Compactness of the closure of the cyclic group in the chosen overgroup. -/
def IsCompactElement [TopologicalSpace H] (x : H) : Prop :=
  IsCompact (closure (Subgroup.zpowers x : Set H))

/-- Some positive power with exponent prime to `p` belongs to `J`. -/
def HasPrimeToPowerIn (p : ℕ) (x : H) (J : Subgroup H) : Prop :=
  ∃ m : ℕ, 0 < m ∧ p.Coprime m ∧ x ^ m ∈ J

/-- Topological unipotence in residue characteristic `p`. -/
def IsTopUnipotent [TopologicalSpace G] (p : ℕ) (u : G) : Prop :=
  Tendsto (fun n : ℕ => u ^ (p ^ n)) atTop (𝓝 1)

/-- The rational factors of `δ`, with finite order tested using the chosen realization. -/
structure IsTwistedJordan [TopologicalSpace G] (p : ℕ) (B : TwistedSpace G X)
    (j : X → H) (δ η : X) (u : G) : Prop where
  factor : δ = B.left u η
  commute : B.right η u = B.left u η
  finite : ∃ m : ℕ, 0 < m ∧ p.Coprime m ∧ j η ^ m = 1
  unipotent : IsTopUnipotent p u

/-- Existence under a rational power condition, and functorial properties of any
factorization. The subgroup test applies also to a Levi or a compact open subgroup. -/
def TwistedJordanStatement : Prop :=
  ∀ (p : ℕ) (_ : p.Prime) {G : Type u} {X : Type v} {H : Type w}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (B : TwistedSpace G X) (i : G →* H) (j : X → H),
    TwistedRealization B i j →
    ((∃ U : OpenSubgroup H, ∀ y ∈ U, IsTopUnipotent p y) →
      ∀ δ, IsCompactElement (j δ) → HasPrimeToPowerIn p (j δ) i.range →
        ∃ η u, IsTwistedJordan p B j δ η u) ∧
    ∀ δ η u, IsTwistedJordan p B j δ η u →
      (∀ η' u', IsTwistedJordan p B j δ η' u' → η = η' ∧ u = u') ∧
      (∀ g, IsTwistedJordan p B j (B.conj g δ) (B.conj g η) (g⁻¹ * u * g)) ∧
      (∀ g, g ∈ B.centralizer δ ↔ g ∈ B.centralizer η ∧ Commute g u) ∧
      ∀ K : Subgroup G, IsClosed (K : Set G) →
        (u ∈ K ↔ HasPrimeToPowerIn p (j δ) (K.map i))

end Langlands.Endoscopy.Weighted
