import Langlands.Endoscopy.Tempered.PositivePairingStatement
import Langlands.Endoscopy.Classification.MultiplicativeActionStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Induction Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable

universe k g r u v w i o a

/-- The composition law on sections and naturality of the normalized
operators recover the action on the inducing space, including its order.
The second assertion specializes to the signed block presentations. -/
def SectionPairingStatement : Prop :=
  (∀ {H : Type k} [Group H] [Finite H]
    {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace G] (P : Subgroup G)
    {V : Type r} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ P V),
    IsSmooth σ →
    ∀ (A : H → V ≃ₗ[ℂ] V) (T : Representation ℂ H (SmoothFunctions P σ))
      (N : H → SmoothFunctions P σ → V),
      (∀ h f, (T h f).1.1 1 = A h (N h f)) →
      (∀ h h' f, N h (T h' f) = A h' (N (h * h') f)) →
      (∃ ρ : Representation ℂ H V, ∀ h, ρ h = (A h).toLinearMap) ∧
      ∀ h, Nonempty (FinitePairedAction.{r,k} (A h).toLinearMap)) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} [NonarchimedeanGroup (B.group x).X]
    (p : B.Presentation x) (c : p.Class),
    (∃ L : R.Translates p c, L.Natural ∧ L.Composes) →
    (∃ ρ : p.Normalizer →* Module.End ℂ (R.Space p c),
      ∀ u : p.Word, (R.selfMap p u c).toLinearMap = ρ (p.word u)) →
    R.ExtensionMultiplicative p c ∧
    ∀ u : p.Word, Nonempty (FinitePairedAction.{r,i} (R.op p u c).extension.toLinearMap)

end Langlands.Endoscopy.Tempered
