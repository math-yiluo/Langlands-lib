import Langlands.Endoscopy.Generic.TableComparison
import Langlands.Endoscopy.Generic.PrincipalDescent

/-! # Principal tests on the identity component of a table group -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification HarmonicAnalysis Tempered
universe u v w i g r o j b h z e a l

/-- On the full even orthogonal row impose the outer average. In every
other row keep all connected tests. -/
def TableChart.projection {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {P : ECR.Parameter.{u,v,w,i} B.C}
    {X : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S P}
    {w' : WhittakerDatum F X.G} (H : TableChart B X w') : Module.End ℂ (SchwartzBruhat X.G) :=
  if B.C.kind P.group = .evenO then
    (2 : ℂ)⁻¹ • (LinearMap.id + (Hecke.TestFunction.pullback H.c.symm.toHomeomorph).toLinearMap)
  else LinearMap.id

/-- The projected principal matching tests satisfy the connected fibre
trace formula for the given Whittaker datum. -/
def PrincipalReadsStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)
    (X : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S (B.P x))
    (w' : WhittakerDatum F X.G) (H : TableChart B X w')
    {G : Type l} [Group G] [TopologicalSpace G] (α : G ≃ₜ* (D.gl x).glGroup.X),
    let R := tablePrincipalTests B D x α H.β
    (∀ f, H.projection (H.projection f) = H.projection f) ∧
    ∀ f h, (R.projected H.projection).Matches f h →
      (X.labels w').Reads ((R.projected H.projection).connected h) (X.θ h)

end Langlands.Endoscopy.Generic
