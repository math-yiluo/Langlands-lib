import Langlands.Representation.Aubert.General.GroupTransport
import Langlands.Representation.Induction.BinaryProductTensor

/-! # Evaluation of induced sections with a full first factor -/

namespace Langlands.Endoscopy.CoTempered
open Induction Induction.BinaryTensor
open scoped TensorProduct
universe g r
set_option maxHeartbeats 900000

/-- If the whole first factor belongs to the inducing subgroup, an equivalence
of the inducing spaces gives a product isomorphism with an evaluation formula. -/
def InitialComponentSectionsStatement : Prop :=
  ∀ {X G H : Type g} [Group X] [Group G] [Group H]
    [TopologicalSpace X] [TopologicalSpace G] [TopologicalSpace H]
    [NonarchimedeanGroup X] [NonarchimedeanGroup G] [NonarchimedeanGroup H]
    [LocallyCompactSpace G] [LocallyCompactSpace H]
    {P : Subgroup X} {Q : Subgroup H} [CompactSpace (LeftQuotient Q)]
    (e : X ≃ₜ* G × H) (hp : ∀ x, x ∈ P ↔ (e x).2 ∈ Q)
    (A : SmoothRep.{0,g,max g r} ℂ G)
    {V W : Type (max g r)} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
    (σ : Representation ℂ P V) (τ : Representation ℂ Q W) (c : (A ⊗[ℂ] W) ≃ₗ[ℂ] V),
    (∀ (p : P) (a : A) (w : W), c (A.representation (e p).1 a ⊗ₜ[ℂ]
      τ ⟨(e p).2, (hp p).mp p.property⟩ w) = σ p (c (a ⊗ₜ[ℂ] w))) →
    ∃ F : Representation.Equiv ((external A.representation (smoothInduced Q τ)).comp e.toMonoidHom)
        (smoothInduced P σ),
      ∀ (a : A) (v : SmoothFunctions Q τ) (x : X), eval P σ (F (a ⊗ₜ[ℂ] v)) x =
        c (A.representation (e x).1 a ⊗ₜ[ℂ] eval Q τ v (e x).2)

end Langlands.Endoscopy.CoTempered
