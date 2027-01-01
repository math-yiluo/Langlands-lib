import Langlands.Endoscopy.Archimedean.FiniteTypeTransfer
import Langlands.Endoscopy.Archimedean.SpectralSum

/-! # A simultaneous linear choice of compact type representatives -/

noncomputable section
namespace Langlands.Endoscopy.Archimedean.CompactTransfer
open PW.Levi PW.Levi.Characters
open scoped Classical

universe u v x l i b c z w a e

/-- One section on all invariant families. A family supported on finitely many
spectral types lifts with both compact type bounds given by the union of the
corresponding single-type bounds. No continuity of the section is imposed. -/
def Tests.LinearBounds (A : Tests.{u,v}) {L : Type l} {X : Type x}
    (C : L → Characters.{x,i,b,c,z} X) (Φ : A.test →ₗ[ℂ] Families (data C))
    {W : Type w} [Group W] (σ : W →* (Families (data C) ≃L[ℂ] Families (data C))) : Prop :=
  (∀ Ω : Finset A.Types, ∃ s : Finset X, ∀ f, A.bounded Ω f →
    SupportedBy (data C) (types C) ↑s (Φ f)) ∧
  ∃ (U : fixed (data C) σ →ₗ[ℂ] A.test) (bound : X → Finset A.Types),
    (∀ F, Φ (U F) = F.val) ∧ ∀ (s : Finset X) (F : fixed (data C) σ),
      SupportedBy (data C) (types C) ↑s F.val → A.bounded (s.biUnion bound) (U F)

/-- The two compact support estimates hold with the same linear section
for all finite spectral supports. -/
def CompactTraceSectionStatement : Prop :=
  ∀ {A : Tests.{u,v}} {X : Type x} (T : TraceModel.{u,v,x,l,i,b,c,z,w,a,e} A X),
    A.LinearBounds T.C T.Φ T.action

end Langlands.Endoscopy.Archimedean.CompactTransfer
