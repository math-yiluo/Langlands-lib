import Langlands.Endoscopy.Classification.LocalReferenceExtension
import Langlands.Endoscopy.SimultaneousTransfer.GeometricTransfer
import Langlands.Endoscopy.SimultaneousTransfer.ChartCriterion
import Langlands.Endoscopy.SimultaneousTransfer.TargetGrading

/-! # The coordinate projection for nonarchimedean transfer charts -/

noncomputable section
namespace Langlands.Endoscopy
open Classification.PacketTable SimultaneousTransfer
universe u w z

def Classification.PacketTable.TransferCoordinate.LocalProjection
    (A : TransferCoordinate.{u,u,w}) : Prop :=
  ∀ q, q ∈ A.projected ↔ A.Conditions q

namespace SimultaneousTransfer.LocalFamily
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {Z : LocalFamily.{u,w} F} {R : RowLaws.{u}}

namespace Grading
variable (A : Z.Grading) (laws : DescentLaws.{u}) (low : Z.LowerExists)

/-- Nonzero evaluations at a single compatible datum already avoid the
irrelevant loci and the relevant loci of strictly higher degree. -/
theorem survives_at {n : ℕ} {e : Z.Ell} {y : (Z.diagram laws).Extended}
    (hy : (Z.diagram laws).CompatibleAt e y)
    (below : (Z.layers laws A low).belowAt e (n+1) y)
    (q : Regular (Z.upper e).φ) (ne : (Z.upper e).tests.eval q (y (Z.top e)) ≠ 0) :
    A.survives n e q := by
  refine ⟨fun r => (Z.other e r).avoids_of_ne laws _ (hy.irrelevant r) q ne, ?_⟩
  intro r p hp h
  exact (Z.targetLevi e r).avoids_of_ne laws _
    ((hy.relevant r).trans (below r p hp h)) q ne

theorem leadingAt (geo : A.TargetGeometry laws) (e : Z.Ell) :
    (Z.layers laws A low).LeadingAt e := by
  intro n y hy below r p hp hd
  apply geo e r p hp
  intro V W detect
  apply detect
  rintro q ⟨hq,k,out⟩
  have he : (Z.targetLevi e r).restrict laws (y (Z.top e)) = y (Z.pair e r) :=
    hy.relevant r
  apply (W.eval laws ⟨q,hq⟩ (y (Z.pair e r))).trans
  apply (congrArg ((Z.Y (Z.pair e r)).tests.eval (W.W.up.ambient ⟨q,hq⟩)) he.symm).trans
  apply ((Z.targetLevi e r).eval laws ⟨_,k⟩ (y (Z.top e))).trans
  change A.degree p = n at hd
  subst n
  exact not_ne_iff.mp fun ne => out (A.survives_at laws low hy below _ ne)

end Grading

namespace ChartCriterion
variable (C : Z.ChartCriterion.{u,w,z} R) (rows : LocalRowComparisonStatement.{u,w})

def coordinate (e : Z.Ell) : TransferCoordinate.{u,u,w} :=
  ⟨Z.diagram R.toDescentLaws,Z.rows R.toDescentLaws,e,C.nonarchimedean rows⟩

theorem localProjection (e : Z.Ell) : (C.coordinate rows e).LocalProjection := by
  obtain ⟨U,hU⟩ := C.comparison rows C.transfer (Z.transfers _ C.ambient.top)
  exact (C.coordinate rows e).projected_iff_conditions C.sourceGrading C.pieces.2 hU
    (C.grading.leadingAt _ _ C.target e)

end ChartCriterion

namespace GeometricTransfer
variable (C : Z.GeometricTransfer.{u,w,z} R) (ss : LeviSemisimpleDescentStatement.{u})
    (rows : LocalRowComparisonStatement.{u,w})

def coordinate (e : Z.Ell) : TransferCoordinate.{u,u,w} :=
  ⟨Z.diagram R.toDescentLaws,Z.rows R.toDescentLaws,e,C.nonarchimedean ss rows⟩

theorem localProjection (e : Z.Ell) : (C.coordinate ss rows e).LocalProjection := by
  obtain ⟨U,hU⟩ := C.comparison rows C.transfer (Z.transfers _ C.ambient.data.top)
  have geo := (C.tower.withDegree.withWeyl C.ambient.coherent).targetGeometry R.toDescentLaws
    (C.target.incidence ss C.ambient.coherent _)
  exact (C.coordinate ss rows e).projected_iff_conditions (C.sourceGrading ss) C.pieces.2 hU
    (C.grading.leadingAt _ _ geo e)

end GeometricTransfer
end SimultaneousTransfer.LocalFamily

namespace Classification.PacketTable
universe v t i g r o a
variable {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,w,i,g,r,o} K} {D : B.Transfers.{t,v,w,i,g,r,o,a}}
    {x : Key K} {s : Packet.A (B.P x).I}

theorem Side.PrincipalChart.lift_of_conditions {M : Multiset B.C.Block} {p : B.Side x M}
    {I : Type g} {row : I → (B.group p.key).ConjugacyRow}
    (C : p.PrincipalChart.{t,v,w,i,g,r,o,a,u,u,z} D row) (h : C.A.LocalProjection)
    {q : C.A.stable.Q} (hq : C.A.Conditions q) :
    ∃ t, p.PrincipalImage D t ∧
      ∀ δ, (B.group p.key).orbital (row δ) (p.atKey rfl t).val = C.read δ q :=
  C.lift ((h q).mpr hq)

theorem Transfers.ReferenceChart.product_of_conditions
    (C : Transfers.ReferenceChart.{t,v,w,i,g,r,o,a,u,u,z} D x s)
    (ha : C.ambient.LocalProjection) (hp : C.pos.A.LocalProjection)
    (hn : C.neg.A.LocalProjection)
    {q : C.ambient.stable.Q} {p : C.pos.A.stable.Q} {n : C.neg.A.stable.Q}
    (hq : C.ambient.Conditions q) (h₁ : C.pos.A.Conditions p) (h₂ : C.neg.A.Conditions n)
    (pair : ∀ δ, C.values q δ = C.pos.read δ p * C.neg.read δ n) :
    q ∈ C.products ∩ (C.ambient.projected : Set _) :=
  ⟨⟨p,(hp p).mpr h₁,n,(hn n).mpr h₂,pair⟩,(ha q).mpr hq⟩

end Classification.PacketTable
end Langlands.Endoscopy
