import Langlands.Endoscopy.Classification.AuxiliaryIsolation
import Langlands.Endoscopy.Classification.DiscreteSamples
import Langlands.Endoscopy.Classification.WholeIsolation

/-! # Discrete packet construction from GL samples and auxiliary comparisons -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.DiscreteSamples
open Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000
universe u v w i g r o a b c d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

section
variable {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    (C : D.DiscreteSamples.{u,v,w,i,g,r,o,a,b,c,d} x)

/-- The isolation is computed from product identities for the GL samples. -/
def isolated (P : ∀ χ, C.provisional.AuxiliaryComparison χ) : C.provisional.Isolation :=
  C.provisional.isolateProducts P

/-- ECR1 precedes the use of principal comparisons at the same degree. -/
theorem construct (good : B.DistinctGood x) (P : ∀ χ, C.provisional.AuxiliaryComparison χ) :
    ECR.ECR1Statement (C.isolated P).packet (D.L x) ∧
    ((∀ y : Key K, y.G.degree ≤ x.G.degree → D.ECR1 y) →
      D.OrderedCharacter x (C.isolated P).packet) :=
  ⟨C.first (C.isolated P), fun firsts ↦ C.ordered firsts good (C.isolated P)⟩

theorem comparisons (good : B.DistinctGood x) (P : ∀ χ, C.provisional.AuxiliaryComparison χ)
    (firsts : ∀ y : Key K, y.G.degree ≤ x.G.degree → D.ECR1 y) : C.provisional.Comparisons D := by
  refine ⟨C.principal, fun s f hf h hm ↦ ?_⟩
  exact (((C.construct good P).2 firsts).ecr2 s f hf h hm).trans ((C.isolated P).distribution s f)

end

variable {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators}
    (C : D.DiscreteSamples.{u,v,w,i,g,max g r,o,a,b,c,d} x)

/-- The isolated branch of the degree induction. No positive presentation
can occur under `DistinctGood`. -/
theorem route (good : B.DistinctGood x) (P : ∀ χ, C.provisional.AuxiliaryComparison χ)
    (ha : (C.isolated P).Assigned) (ops : R.InductionOperators x)
    (reg : B.C.kind (B.P x).group = .evenO → 0 < x.G.degree ∧ (B.group x).haar.Regular) :
    R.TraceRoute.{u,v,w,i,g,r,o,a,b,c,d} x C.provisional.normalized := by
  refine ⟨.inl ⟨good,C.provisional,C.isolated P,ha,rfl⟩,C.principal,fun firsts ↦ ?_⟩
  have G := C.generators firsts good (C.isolated P)
  refine ⟨ops,G.charts,?_,?_,?_⟩
  · intro s f hf
    obtain ⟨t,hm,e⟩ := G.pairs s f hf
    exact ⟨t,hm,e.trans ((C.isolated P).distribution s f)⟩
  · intro p hp
    exact (good.noProper.false (p.proper hp)).elim
  · intro he
    exact ⟨(reg he).1,(reg he).2,C.vanish firsts he⟩

end Langlands.Endoscopy.Classification.PacketTable.Transfers.DiscreteSamples
