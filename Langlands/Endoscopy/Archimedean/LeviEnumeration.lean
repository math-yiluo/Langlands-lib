import Langlands.Endoscopy.Archimedean.RationalLeviWeyl

/-! # Indexing all twisted Levis containing a given Levi space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Archimedean

open MW MW.LeviSpace

universe u v

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}

/-- Inclusion of the embedded twisted Levi spaces on every test scheme. -/
def LeviInclusion (A B : LeviSpace θ) : Prop :=
  ∀ T, A.leviPoints θ T ⊆ B.leviPoints θ T

/-- Minimality among the rational twisted Levi spaces. -/
def MinimalLevi (A : LeviSpace θ) : Prop :=
  ∀ B : LeviSpace θ, LeviInclusion B A → LeviInclusion A B

/-- One presentation of each embedded twisted Levi above the base.
Transport by the identity detects equality of embedded subspaces. -/
structure LeviEnumeration (A : LeviSpace θ) (L : Type v) where
  space : L → LeviSpace θ
  above : ∀ a, LeviInclusion A (space a)
  covers : ∀ B : LeviSpace θ, LeviInclusion A B → ∃ a, B.Transports (space a) 1
  unique : ∀ a b, (space a).Transports (space b) 1 → a = b

/-- There are finitely many such spaces. In any enumeration a rational
normalizer of the base induces a unique target for each index. -/
def LeviEnumerationStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
    (A : LeviSpace θ),
    (∃ n : ℕ, Nonempty (LeviEnumeration A (Fin n))) ∧
    ∀ {L : Type v} (M : LeviEnumeration A L), Finite L ∧
      (∀ a, A.points ≤ (M.space a).points) ∧
      ∀ g : rationalPoints G, A.Transports A g →
        ∀ a, ∃! b, (M.space a).Transports (M.space b) g

end Langlands.Endoscopy.Archimedean
