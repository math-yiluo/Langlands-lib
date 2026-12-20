import Langlands.Endoscopy.CoTempered.SelectedApplication
import Langlands.Endoscopy.CoTempered.StarRealization
import Langlands.Endoscopy.Classification.LocalSystem
import Langlands.Endoscopy.Classification.NormalizerGroup

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification GenericIntertwining
open scoped Classical
universe t v k i g r o a u y

namespace SelectedReflection
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
  (R : D.Operators) {x : Key K}

def transport {H H' : LocalGroup.{g}} (h : H = H') : H.X →* H'.X :=
  h ▸ MonoidHom.id H.X

/-- Mark the component by its block, allowing another occurrence of that block. -/
def Marks {m : StarMember.{g,r,i,o}} (e : Option m.J)
    (p : B.Presentation x) (j : Fin p.t) : Prop :=
  (B.C.goodType (B.P x).group (p.gl j) →
    ∃ l : (B.P x).I, HEq e (some l) ∧ (B.P x).block l = p.gl j) ∧
  (¬ B.C.goodType (B.P x).group (p.gl j) → e = none)

/-- In the middle factor the operator is the normalized reflection of the indicated
presentation, with its extension, in possibly different coordinates. -/
def Middle {m : StarMember.{g,r,i,o}} (e : Option m.J)
    {Y : SmoothRep.{0,g,y} ℂ m.group.X} (A : Y.representation.IntertwiningMap Y.representation)
    (h : m.group = B.group x) : Prop :=
  ∃ (p : B.Presentation x) (j : Fin p.t) (z : p.Word) (d : (B.packet p.residual).Occ),
    p.word z = p.reflGen j ∧ Marks (m := m) e p j ∧
    let c := (B.packet p.residual).toSupport d
    ∃ E : Y.representation.Equiv ((R.ind p c).comp (transport h)),
      ∀ f, E (A f) = R.selfMap p z c (E f)
end SelectedReflection

/-- The selected standard under the vertical map and the normalized top reflection.
The residual operator for odd length is given on the middle induction. -/
def SelectedReflectionStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V)) (ψ : G.Param),
    L.PacketInput G → L.TemperedInput G →
    let B := L.table G.extension
    ∀ (p : B.Presentation (G.key ψ)) (X : StarData.{u,g,max g r,i,o})
      (H : StarKeyData X B p) (M : StarMaps X) (C : MainDiagram.Column M.P₂ X.I)
      (Q : Parabolic X.G) (U : Subgroup X.G),
      M.vertical = C.vertical → M.JacquetData Q U → M.Reordering C Q U →
      HaveSameJordanHolderFactors (Rep.of M.P₂.act) (Rep.of C.P₁.act) →
      ∀ T : StarMaps.TopStages.{u,g,max g r,i,o,y} M, T.glOp = 1 →
        (Even X.b → T.midOp = 1) →
        (¬ Even X.b → X.nτ ≤ G.degree ∧ SecondCountableTopology (B.group H.τ).X ∧
          SelectedReflection.Middle (L.ops G.extension) (x := H.τ) (m := X.residual)
            (Y := T.Y) X.eτ T.midOp (congrArg StarMember.group H.residual)) →
        M.Specialization ∧ (Even X.b → M.top = 1)

end Langlands.Endoscopy.CoTempered
