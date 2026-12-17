import Langlands.Representation.Induction.OpenSubgroupRestriction
import Mathlib.Analysis.Complex.Basic

/-! # Smooth induction from a subgroup inside the identity component -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Induction

universe g v

section
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (P : Subgroup G) (H : OpenSubgroup G) {V : Type v} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ P V)

/-- Maps intertwining right translation on connected and ambient sections. -/
abbrev SectionIntertwiner :=
  Representation.IntertwiningMap
    (smoothInduced (P.comap H.toSubgroup.subtype) (openSubgroupInducingRepresentation P H σ))
    ((smoothInduced P σ).comp H.toSubgroup.subtype)

/-- A connected section included in the ambient induction by zero extension. -/
def ExtendsInductionByZero (j : SectionIntertwiner P H σ) : Prop :=
  (∀ f h, eval P σ (j f) (h : H) = eval _ _ f h) ∧
    ∀ f g, g ∉ H → eval P σ (j f) g = 0

/-- Restriction on the two cosets is inverse to assembling translated sections. -/
def RecoversSections (ε : G) (j : SectionIntertwiner P H σ) : Prop :=
  let put := j.toLinearMap.coprod (smoothInduced P σ ε ∘ₗ j.toLinearMap)
  let get := fun F => (openSubgroupInductionRestrict P H σ F,
    openSubgroupInductionRestrict P H σ (smoothInduced P σ ε F))
  Function.LeftInverse get put ∧ Function.RightInverse get put

end

/-- The connected restriction and restriction after right translation recover
the two sections of the ambient induction. The inducing action `σ` may already
include the normalizing character. -/
def TwoPieceInductionStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (P : Subgroup G) (H : OpenSubgroup G) (ε : G),
    P ≤ H.toSubgroup → ε ∉ H → ε * ε = 1 → (∀ x : G, x ∈ H ∨ ∃ h : H, x = ε * h) →
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ P V),
    ∃ j : SectionIntertwiner P H σ,
      ExtendsInductionByZero P H σ j ∧ RecoversSections P H σ ε j

end Langlands.Endoscopy.Tempered
