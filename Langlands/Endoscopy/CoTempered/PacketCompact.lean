import Langlands.Endoscopy.CoTempered.MarkedPacket
import Langlands.Endoscopy.CoTempered.PacketImages
import Langlands.Endoscopy.CoTempered.SortedCharts
import Langlands.Endoscopy.CoTempered.RefinedPaths

/-! # A compact diagram over the marked packet parabolic -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open GenericIntertwining PairedExtension Mixed

universe u g r i o t v k a j l
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 100000

namespace PacketSeries
variable {V : Type t} [Group V] [TopologicalSpace V]
  (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
  {G : Index (Quadratic V)} {ψ : G.Param} {p : (L.table G.extension).Presentation (G.key ψ)}
  {X : StarData.{u,g,max g r,i,o}} [NonarchimedeanGroup X.G] [SecondCountableTopology X.G]
  (T : StarKeyData X (L.table G.extension) p)
  (Y : Index (Quadratic V)) (ψ₁ : Y.Param)
  {A : SortedModel X} {Q : Parabolic X.G} (C : A.Refined Q)

/-- Data on the two parabolics and the inner inductions. The maximal series
is built on the section of the packet Levi and the marked support. -/
structure PacketCompact where
  M : Model (L.table G.extension) p.residual X.ambient.group
    ((L.transfer Y.extension).gl (Y.key ψ₁)).glGroup ((L.transfer Y.extension).gl (Y.key ψ₁)).rep
  model : IsBlockModel (L.ops G.extension) p T.one T.j M
  U : OpenSubgroup X.G
  D : Parameters M.P U
  S : Standard (L.transfer Y.extension) (Y.key ψ₁)
  W : Type j
  [add : AddCommGroup W]
  [mod : Module ℂ W]
  q₀ : W →ₗ[ℂ] ((L.table G.extension).group p.residual).model (inducingClass L T).val
  n : ℕ
  e : Fin n → ℝ
  upper : UpperSeries.{g,max g r} X.factors.b n U
  columns : Columns (maximal M D (selected T)) (maximalLift M D (selected T))
    (maximalCoordinates M D (selected T)) S q₀ upper e
  F : ∀ s, ((maximal M D (selected T)).induced s).act.IntertwiningMap
    (((maximal M D (selected T)).translate (maximalLift M D (selected T))).induced s).act
  value : ∀ f (k : U), (maximalCoordinates M D (selected T)).value ((F 0 f).1.1 k.val) =
    ((M.op (selected T)).normalized ((maximalCoordinates M D (selected T)).source f)).1.1 k.val
  charts : SortedModel.Refined.Charts C (upper.P₂.onLine e) upper.w₂
  factors : charts.Factors (upper.sorted (exponents X.factors.b e 0))

attribute [instance] PacketCompact.add PacketCompact.mod

namespace PacketCompact
variable {L T Y ψ₁ C} (Z : PacketCompact.{u,g,r,i,o,t,v,k,a,j} L T Y ψ₁ C)
  {paired : X.I.act.IntertwiningMap X.I.act}
  (b : Binary (T := T) paired Z.M)

abbrev images := Z.columns.images Z.F

/-- Both compact columns have the maximal packet parameter as their common
image, with the Weyl translation on the right. -/
def refined : RefinedCompact L T paired Y ψ₁ C where
  decomp := Z.charts.decomposition _ Z.factors
  U := Z.U
  F := Z.images.diagram
  M := Z.M
  S := Z.S
  fine := Z.charts.fine
  target := Z.charts.target
  maximal := maximalCoordinates Z.M Z.D (selected T)
  topZero := Z.charts.topZero _ Z.factors
  maxZero := Series.normalized_of_compact _ _ (maximalCoordinates Z.M Z.D (selected T))
    (Z.M.op (selected T)) (Z.F 0) Z.value
  binary := b.binary
  packet := b.packet

def slices : (Z.refined b).F.Slices (Z.refined b).maximal (Z.refined b).S Z.q₀ :=
  Z.columns.slices Z.F

theorem representative : Z.images.w.rep = Z.M.w.rep := rfl

variable {Λ : Type l} {S₀ : StandardModules.{g,max g r,l} Λ}
  {N : p.Counts} {y : N.Occ} (m : StarMarked (L.ops G.extension) S₀ T N y)
  (op : HEq paired ((L.ops G.extension).blockOp p T.one T.j p.flipAll
    (((L.table G.extension).packet p.residual).toSupport y.1)).selfMap)

include m op in
theorem atMark (block : StarBlockModelStatement.{u,g,max g r,i,o,t,v,k,a}) :
    Nonempty (Binary (T := T) paired Z.M) :=
  marked m paired op Z.M block Z.model

end PacketCompact
end PacketSeries
end Langlands.Endoscopy.CoTempered.MainDiagram
