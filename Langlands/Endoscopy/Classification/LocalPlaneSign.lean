import Langlands.Endoscopy.Classification.LocalAubertGL
import Langlands.Endoscopy.Classification.LocalPlaneTwist

/-! # The terminal sign for an ordinary degree-two GL comparison -/

noncomputable section
namespace Langlands.Endoscopy
open TwistedAubert
universe u v w i g r o a l b d

namespace TwistedAubert.GLComplex

private theorem plane_op_of_degree {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {n : ℕ} (X : GLComplex.{b,d} H n) (hn : n = 2)
    (hθ : ∀ g, X.θ g = Shimura.KottwitzDual.twist n E.Carrier g)
    (ht : ∀ v, X.T v = v) (k : ℕ) :
    letI := H.topology
    ∀ z : X.traceDiagram.V k, X.traceDiagram.op k z = z := by
  subst n
  exact X.plane_op ⟨hθ, ht⟩ k

end TwistedAubert.GLComplex

namespace Classification.PacketTable.GLComparison
open AubertFamily
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {D : Transfers.{u,v,w,i,g,r,o,a} B} {x : Key K} {s : B.Swap x}
    {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D s H)

/-- The pinned ordinary degree-two twist, with identity extensions on
both standard representations. -/
def PlaneExtensions : Prop :=
  x.G.degree = 2 ∧
  (∀ g, Y.X.θ g = Shimura.KottwitzDual.twist x.G.degree E.Carrier g) ∧
  (∀ z, (D.gl s.original).extension z = z) ∧ ∀ z, (D.gl x).extension z = z

set_option maxHeartbeats 800000 in
theorem detects_plane (h : Y.PlaneExtensions) (hk : Y.shape.length = 2) :
    letI := H.topology
    ∀ t : (Y.X.last (Y.shape.length - 1)).val.representation.IntertwiningMap
        (glRep D x Y.target), t ≠ 0 → Y.Detects (-1) := by
  let := H.topology
  intro t ht
  have hT (v : Y.X.A) : Y.X.T v = v := by
    apply Y.input.injective
    exact (Y.operator v).trans (h.2.2.1 _)
  let k := Y.shape.length - 1
  have hq := (Y.X.resolves Y.shape Y.supported).2.2
  have hv : ∃ v, (t.comp (Y.X.projection k)) v ≠ 0 := by
    by_contra! hn
    apply ht
    ext z
    obtain ⟨v, rfl⟩ := hq z
    exact hn v
  obtain ⟨v,hv⟩ := hv
  refine ⟨t,v,hv,?_⟩
  rw [Y.X.plane_op_of_degree h.1 h.2.1 hT]
  have he : (-1 : ℂ) ^ (Y.shape.length - 1) * (-1) = 1 := by
    rw [hk]
    norm_num
  rw [he, one_smul]
  exact (h.2.2.2 _).symm

end Classification.PacketTable.GLComparison
end Langlands.Endoscopy
