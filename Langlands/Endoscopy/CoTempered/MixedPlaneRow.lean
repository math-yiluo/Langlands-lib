import Langlands.Endoscopy.CoTempered.MixedPlaneDegree
import Langlands.Endoscopy.CoTempered.MixedPlaneInduction
import Langlands.Endoscopy.CoTempered.MixedPlane
import Langlands.Endoscopy.CoTempered.MixedSelectFamily
import Langlands.Endoscopy.Classification.MultiplicativeActionProof

/-! # A mixed comparison from the standard modules and a split plane weight -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedPlane
open Langlands.Endoscopy.Classification Packet SmoothRep MixedRealization
open scoped Classical
universe u g r i o w t v k a l h
set_option maxHeartbeats 2600000

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}

theorem finiteAction {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {R : J.Operators} {x : Key K} {p : B.Presentation x} (norm : PacketCoordinates.Normalized R p) :
    MixedFiniteAction R p := by
  refine ⟨p.Normalizer, inferInstance, inferInstance, p.word, fun c => ?_⟩
  exact PacketTable.Transfers.Operators.multiplicativeAction R p c (norm c).1
    (norm c).2.1 (norm c).2.2

variable {L : LocalSystem.{t,v,k,i,g,r,o,a} V} {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {names : MixedKeys.Names c} (P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg))
    {j : Fin P.q.t} (D : InnerKeys P.q j) (N : P.p.Counts) (H : P.q.Counts)

/-- The two comparisons of standard modules use the same residual family as
selection. Reordering is relative to the smooth induction of a torus character. -/
structure Row where
  J : MixedAubert.Comparison P.p N P.q H
  d : Key K
  e : Key K
  groupD : d.G = P.q.residual.G
  groupE : e.G = P.y.G
  diagD : d.G.Tempered d.ψ
  diagE : e.G.Tempered e.ψ
  I : MixedSelect.FamilyInput.{u,g,r,i,o,w,t,v,k,a,l,h} c C dual hρ hg P.p.residual P.q.residual D.base d
  family : MixedHead.Family (L.table K) D.z P.y
  U : MixedHead.Comparison D.z P.y e (L.transfer K)
    { (MixedShift.replacement c.X C dual hρ hg).blocks with base :=
      (MixedShift.replacement c.X C dual hρ hg).blocks.extend (MixedShift.replacement c.X C dual hρ hg).blocks.base } family
  param₀ : IrreducibleIsoClass.{0,g,r} ℂ ((L.table K).group P.q.residual).X → Option (TemperedBlockMultiset W)
  param : IrreducibleIsoClass.{0,g,r} ℂ ((L.table K).group P.y).X → Option (TemperedBlockMultiset W)
  detects₀ : ∀ π : LocalGroup.Irr.{g,r} ((L.table K).group P.q.residual),
    ((L.table K).group P.q.residual).Tempered π → param₀ π.val ≠ none
  detects : ∀ π : LocalGroup.Irr.{g,r} ((L.table K).group P.y),
    param π.val ≠ none → ((L.table K).group P.y).Tempered π
  diagonal : ∀ i, param₀ (MixedHead.identify P.q.residual d I.Q.same (((L.table K).packet d).label i)).val =
    some (MixedShift.replacement c.X C dual hρ hg).blocks.diagonal
  tempered : TemperedInduction (L.ops K) P.q (MixedShift.replacement c.X C dual hρ hg).blocks param₀ param
  weight : D.Weight
  reorder : ∀ i, Reordering (L.ops K) P.q (I.F.standard i) (((L.table K).group D.z).binaryInduced weight.χ)
    ((L.table K).packet D.z).label family.standard

variable {P D N H}

/-- Only the split inner induction uses the binary packet decomposition.
Both diagonal packets are in the ordinary tempered range. -/
def Row.models (A : Row.{u,g,r,i,o,w,t,v,k,a,l,h} P D N H)
    (split : BinaryPairingStatement.{g,r,i,o}) (binary : BinaryTempered V) (bound : BinaryBound (L.table K))
    (point : (L.table K).TrivialEndpoint) (temp : L.ComponentTemperedInput c.key.G)
    (range : StandardRange (L.table K)) (base : D.base.G = Index.splitEven 0)
    (hd : (L.table K).C.dim (P.q.gl j) = 1)
    (good : (L.table K).C.goodType ((L.table K).P c.key).group (c.pres.gl c.T.j))
    (real : (L.ops K).Realizes P.q H) (norm : PacketCoordinates.Normalized (L.ops K) P.p) :
    MixedPlane (L.ops K) P.p N P.q H D.base D.z (MixedShift.replacement c.X C dual hρ hg).blocks := by
  have hi : P.y.G.degree ≤ c.key.G.degree := by rw [P.group]; exact P.smaller.le
  have packet := D.splitPacket temp point hi P.one' base hd
  have line := D.goodLine (P := P) range hd good
  have diag := diagonalMembers P D base binary bound temp A.groupD A.groupE A.diagD A.diagE
  exact ⟨packet.single,P.group,A.J,A.I.F,A.family,A.d,A.e,A.groupD,A.groupE,A.I.Q,A.U,
    diag.1,diag.2,real,finiteAction norm,A.param₀,A.param,A.detects₀,A.detects,A.diagonal,A.tempered,
    A.weight.joint (F := A.I.F) (U := A.family) split hd line packet A.reorder⟩

/-- The two correspondences of occurrences are available before choosing
any standard modules, by the smaller-degree packet hypothesis. -/
theorem counts (Q : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg))
    (packet : L.PacketInput c.key.G) :
    (∃ N, (L.ops K).Realizes Q.p N) ∧ (∃ H, (L.ops K).Realizes Q.q H) := by
  have lower : ∀ x : Key K, x.G.degree < c.key.G.degree → (L.ops K).Compatible x := by
    rintro ⟨G,e,ψ⟩ le
    subst K
    exact (packet.2 G le ψ).2.1
  exact ⟨lower _ Q.smaller Q.p, lower _ (by rw [Q.group]; exact Q.smaller) Q.q⟩

end Langlands.Endoscopy.CoTempered.MixedPlane
