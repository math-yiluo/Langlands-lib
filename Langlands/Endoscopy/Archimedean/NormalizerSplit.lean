import Langlands.Endoscopy.Archimedean.EllipticRestriction
import Langlands.Endoscopy.Archimedean.SplitActions
import Langlands.Representation.RealReductive.InnerType

/-! # The action of a twisted normalizer on the split component -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe u v w d k

/-- The inducing representation restricted to the zero Levi, up to unitary
identification. No split exponent or choice of action on the split part
is included. -/
def NormalizerLift.HasRestriction {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸]
    [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ}
    (p : NormalizerLift.{u,v,w} B ω) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{u,w} P.zeroLeviSubgroup) : Prop :=
  ∃ (h : P.leviSubgroup = p.levi) (U : p.rep.Space ≃ₗᵢ[ℂ] σ.Space), ∀ a x,
    U (((p.onLevi P h).restrictToZeroLevi P).action a x) = σ.action a (U x)

/-- A single Lie action at a base point, preserving the split centre,
controls every twisted normalizer. The normalized elliptic indices with
prescribed restriction to the zero Levi form a finite set. -/
def NormalizerSplitStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} (P₀ P : ParabolicPair R)
    {X : Type v} (B : TwistedSpace G X) (δ : X) (θ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra),
    R.IsInnerType → (∀ Y, B.ad δ (R.exp Y) = R.exp (θ Y)) →
    (∀ Z ∈ R.lieSplitComponent, θ Z ∈ R.lieSplitComponent) →
    (∃ n : ℕ, 0 < n ∧ ∀ z ∈ Subgroup.center G, (B.ad δ)^[n] z = z) →
    (∀ γ, (∀ g, B.ad γ g ∈ P.leviSubgroup ↔ g ∈ P.leviSubgroup) →
      ∃ A ∈ splitActions P θ, (∃ m : ℕ, 0 < m ∧ ∀ Y, A^[m] Y = Y) ∧
        ∀ Y, B.ad γ (P.splitPartExp Y) = (P.splitPartExp (A Y) : G)) ∧
    ∀ (ω : G →* ℂ), (∀ g, ‖ω g‖ = 1) →
      ∀ (σ : HilbertRepresentation.{u,w} P.zeroLeviSubgroup) {I : Type k}
        (s : EllipticSection.{u,v,w,d,k} P₀ B ω I),
        {i | (s.rep i).val.HasRestriction P σ}.Finite

end Langlands.Endoscopy.Archimedean
