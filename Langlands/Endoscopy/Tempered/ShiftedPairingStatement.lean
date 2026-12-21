import Langlands.Endoscopy.Tempered.PositivePairingStatement
import Langlands.Endoscopy.Classification.MultiplicativeActionStatement
import Langlands.Endoscopy.Tempered.ResidualNaturalityStatement
import Langlands.Endoscopy.Classification.LeviSignedTrace

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable

universe m v k u w i g r o a

/-- Change the inducing extension by a fixed involution. In a signed
presentation this yields exactly the full shifted operator used in the trace. -/
def ShiftedPairingStatement : Prop :=
  (∀ {M : Type m} [Group M] {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ M V) (θ : M ≃* M) (ε : M),
    θ ε = ε → ε ^ 2 = 1 →
    ∀ (A : Representation.Equiv (π.comp θ.symm.toMonoidHom) π), FinitePairedAction.{v,k} A.toLinearMap →
    ∃ B : Extension (θ.trans (MulAut.conj ε)) π,
      B.toLinearMap = (π ε).comp A.toLinearMap ∧
      Nonempty (FinitePairedAction.{v,v} B.toLinearMap)) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} [NonarchimedeanGroup (B.group x).X]
    (p : B.Presentation x) (U : R.linear.Twists p) (c : p.Class),
    R.SignedLifts p U →
    (∃ L : R.Translates p c, L.Natural ∧ L.Composes) →
    (∃ ρ : p.Normalizer →* Module.End ℂ (R.Space p c),
      ∀ u : p.Word, (R.selfMap p u c).toLinearMap = ρ (p.word u)) →
    ∀ (z : p.Word) (ε : (B.group p.residual).X), ResidualComponent B p.residual z.s₀ ε →
    let θ := (R.lift p z.toWeyl).act.toMulEquiv
    ∃ A : Extension (θ.trans (MulAut.conj (1, ε))) (R.linear.inducing p c),
      A.toLinearMap = R.shifted p z.toWeyl z.s₀ ε c ∧
      Nonempty (FinitePairedAction.{r,r} A.toLinearMap)

end Langlands.Endoscopy.Tempered
