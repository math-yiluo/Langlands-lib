import Langlands.Endoscopy.Tempered.ResidualNaturalityStatement
import Langlands.Endoscopy.Tempered.LeviNaturalityStatement
import Langlands.Endoscopy.Classification.LeviSignedTrace

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable

universe u v w i g r o a

/-- On a signed presentation the scalar comparison and residual component data
suffice to descend the shifted operators through all connected intertwiners. -/
def SignedLeviNaturalityStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (U : R.linear.Twists p)
    (z : p.Word) (ε : (B.group p.residual).X),
    let P := B.packet p.residual
    (∀ j k, P.label j = P.label k → P.pairing j = P.pairing k) →
    ResidualComponent B p.residual z.s₀ ε →
    (∀ k, R.ScalarAt p U z.toWeyl ((B.P p.residual).family.centralRelations.mkQ z.s₀)
      (P.toSupport k) (B.sign p.residual k z.s₀)) →
    let H := (⊤ : Subgroup (R.linear.tuples p)).prod (residualGroup B p.residual)
    let τ := fun k => R.linear.inducing p (P.toSupport k)
    let θ := (R.lift p z.toWeyl).act.toMulEquiv.trans (MulAut.conj (1, ε))
    ∃ A : ∀ k, Extension θ (τ k),
      (∀ k, (A k).toLinearMap = R.shifted p z.toWeyl z.s₀ ε (P.toSupport k)) ∧
      NaturalOn H τ A

end Langlands.Endoscopy.Tempered
