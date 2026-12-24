import Langlands.Endoscopy.Tempered.PinnedExteriorStatement
import Langlands.Endoscopy.Tempered.ExteriorDetectionStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open GenericIntertwining Whittaker InducedWhittaker FiniteLocal
open scoped Classical

universe u v w i g r o a j t q f k l

set_option maxHeartbeats 2800000 in
/-- Exterior generic normalization, using the connected open cell at the
split zero endpoint and the full open cell in positive residual degree. -/
def PinnedBranchesStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) [NonarchimedeanGroup (P.B.group P.x).X]
    [SecondCountableTopology (P.B.group P.x).X] [NonarchimedeanGroup P.H]
    (S : P.SignedSource.{u,v,w,i,g,r,o,a,j,t,q,f,k}) (e : Equiv.Perm (Fin P.p.t))
    (δ : (P.B.group P.x).X) (U : Subgroup (P.B.group P.x).X) (χ : U →* ℂˣ),
    let s := P.p.component P.z + (P.B.P P.x).sArthur
    ∀ h : ExteriorDatum P.B P.x P.D s δ U χ,
    let hu : U ≤ P.H := h.2.2.2.2.2.1
    let hδ : Outer.Preserves δ U χ := h.2.2.2.2.2.2.1
    (∃ n, Nonempty (P.R.Splitting P.p n)) →
    ((0 < P.p.residual.G.degree ∧ S.ConnectedLines ∧
      Cells P.parabolic (model P).project (model P).half U χ (S.A.prod S.N₀) (character S.α S.ξ) ∧
      ∀ b, IsSmooth ((P.inducingAt b).comp (model P).project)) ∨
     (P.B.TrivialEndpoint ∧ P.p.residual.G = Index.splitEven 0 ∧ Nonempty P.residualOcc ∧
      P.parabolic ≤ P.H ∧ Cells (intersection P) (project P) (half P) (U.subgroupOf P.H)
        (χ.comp (Subgroup.subgroupOfEquivOfLe hu).toMonoidHom) (S.A.prod S.N₀) (character S.α S.ξ) ∧
      ∀ b, IsSmooth ((P.inducingAt b).comp (project P)))) →
    (∀ c : P.p.Class,
      let π := P.R.linear.inducing P.p c
      let L := functionals (S.A.prod S.N₀) (character S.α S.ξ) π
      Nontrivial L → ∃ (Z : P.R.GenericRealization P.p c) (u : Lift Z.model.D Z.model.D),
        u.rep = (Z.model.levi (1, S.ε) : (P.B.group P.x).X) * (Z.lift P.z.toWeyl).rep ∧
        let τ := Z.model.rep π
        PinnedExterior.{g,r,l} (P.rootWord e) P.H U χ δ hδ Z.model.D u τ
          (u.normalizedOperator τ (Z.family τ) (Z.scalar P.z.toWeyl)) L) →
    (S.Exterior ∨ S.ExteriorCell) ∧ P.OuterData

end Langlands.Endoscopy.Tempered
