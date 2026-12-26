import Langlands.Endoscopy.Archimedean.LeviTraceSupport
import Langlands.Endoscopy.Archimedean.InducedTypes

/-! # Finite levels in the elliptic sections from compact types -/

noncomputable section
open Langlands.RealReductive Langlands.FiniteVectors

namespace Langlands.Endoscopy.Archimedean

universe u v w d k y

namespace CompactTransfer

/-- An increasing exhaustion of the compact dual up to isomorphism. -/
structure TypeExhaustion (A : Tests.{u,v}) where
  types : ℕ → Finset A.Types
  mono : Monotone types
  covers : ∀ τ : A.Types, ∃ n, ∃ σ ∈ types n, Nonempty (σ.rep.Equiv τ.rep)

end CompactTransfer

open CompactTransfer

/-- The index first occurs at level `r j` among the compact models for the
iterated induction. -/
def LeviSection.HasLevels {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {R : RealReductiveGroup 𝔸 G} {ω : G →* ℂ} {J : Type k}
    (S : LeviSection.{u,w,d,k,y} R ω J) {X : Type v} [TopologicalSpace X]
    {B : TwistedSpace G X} (hB : B.IsTopological) (δ : X)
    (E : TypeExhaustion (Tests.smooth R B hB δ)) (r : J → ℕ) : Prop :=
  ∀ j n, r j ≤ n ↔ ∃ τ ∈ E.types n, ∃ M ∈ S.models hB δ j,
    Occurs (A := Tests.smooth R B hB δ) τ M.action

/-- Finite levels for the compact dual and for elliptic indices in the full Levi.
Every exhaustion detects each index, and only finitely many at each stage. -/
def LeviLevelsStatement : Prop :=
  (∀ (A : Tests.{u,v}) [SecondCountableTopology A.K], Nonempty (TypeExhaustion A)) ∧
  (∀ (A : Tests.{u,v}) (E : TypeExhaustion A) (f : A.test),
    (∃ n, A.bounded (E.types n) f) ↔ IsFiniteVector A.left f.val ∧ IsFiniteVector A.right f.val) ∧
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ {X : Type v} [TopologicalSpace X] (B : TwistedSpace G X) (hB : B.IsTopological)
      (δ : X) (ω : G →* ℂ), (∀ g, ‖ω g‖ = 1) →
    ∀ {J : Type k} (S : LeviSection.{u,w,d,k,y} R ω J)
      (E : TypeExhaustion (Tests.smooth R B hB δ)),
      (∃! r : J → ℕ, S.HasLevels hB δ E r) ∧ Countable J ∧
      ∀ r, S.HasLevels hB δ E r → ∀ n, {j | r j ≤ n}.Finite

end Langlands.Endoscopy.Archimedean
