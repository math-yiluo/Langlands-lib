import Langlands.Endoscopy.Tempered.CentralExchangeStatement
import Langlands.Endoscopy.Classification.ProperInduction

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification MeasureTheory

universe u v w i g r o a

namespace InducedLabels
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    (R : D.Operators) {x : Key K} (q : B.Presentation x)

/-- Principal matching against the ordinary induced traces, before splitting
the inductions or marking the target packet. -/
def PrincipalInduction : Prop :=
  ∀ f h, (D.L x).matching (D.L x).principal f h →
    (D.L x).extendedTheta f = (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ *
      ∑ j : (B.packet q.residual).Occ,
        let c := (B.packet q.residual).toSupport j
        Character.distribution (B.group x).haar (R.ind q c) (R.adm q c) h.val

/-- Preservation of temperedness for the actual normalized inductions at
this presentation, with the general linear parameters of Arthur length one. -/
def PreservesTempered : Prop :=
  letI := borel ((B.group x).X ⧸ Subgroup.center (B.group x).X)
  haveI : BorelSpace ((B.group x).X ⧸ Subgroup.center (B.group x).X) := ⟨rfl⟩
  (∀ j, B.C.arthurDim (q.gl j) = 1) →
    ∀ c : q.Class, (B.group q.residual).Tempered c.val →
      IsTemperedModCenter (R.ind q c) Measure.haar

/-- Data of a proper induction with at most one inserted good pair.
If all inserted blocks are of other types there is no need to exchange factors. -/
structure InductionInput (A : Presentations R q) : Prop where
  proper : 0 < q.t
  single : Subsingleton {j // B.C.goodType (B.P x).group (q.gl j)}
  disjoint : (A.counts q).Disjoint
  assigned : Assigned R q (A.counts q)
  shift : ((∀ j, ¬ B.C.goodType (B.P x).group (q.gl j)) ∧
      (∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b)) ∨
    ((B.P x).bad = 0 ∧ PacketTable.SemisimpleParameters K ∧ ExchangeRows D q)
  principal : PrincipalInduction R q
  tempered : PreservesTempered R q

end InducedLabels

open InducedLabels

/-- The proper branch of `LocalSystem.Early.tempered`, retaining the
occurrence correspondence for the specified presentation. -/
def InducedStageStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W]
    (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (C : Comparisons W)
    (G : Index (Quadratic W)) (φ : G.Param),
    (L.claims C).Below G → G.Tempered φ →
    ∀ (q : (L.table G.extension).Presentation (G.key φ))
      (A : Presentations (L.ops G.extension) q),
      InductionInput (L.ops G.extension) q A →
      (∀ u : q.Word, u.perm = 1 → Supported (L.ops G.extension) q u) →
        L.Relations G φ ∧ ((L.table G.extension).packet (G.key φ)).MultiplicityFree ∧
        (L.table G.extension).TemperedMembers (G.key φ) ∧
        (L.ops G.extension).Realizes q (A.counts q)

end Langlands.Endoscopy.Tempered
