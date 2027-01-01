import Langlands.Endoscopy.CoTempered.ArthurSubgroup
import Langlands.Endoscopy.CoTempered.ArthurChartCuts

/-! # Regular subgroup data for the merged general linear induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter UntwistedGL
open scoped TensorProduct
universe u v w i g r o k n m a z d f l

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false

namespace Presentation
variable {E : Blocks.{u,v,w}} {S T : Level.{u,v,w,i,g,r,o,m} E} {t : ℕ}
    {P : Presentation.{u,v,w,i,g,r,o,k,n,m} S T t}

/-- Models of the merged GL self-intertwiners. The subgroup comparison
is on inducing vectors and regular lines for each residual occurrence. -/
structure ArthurMerge (A : P.ArthurModels) (J : P.Merged)
    (hc : IsClosed (J.shape.parabolic E.E : Set (GeneralLinear J.rank E.E)))
    [LocallyCompactSpace (GeneralLinear J.rank E.E)]
    [NonarchimedeanGroup (GeneralLinear J.rank E.E)] where
  w : {σ : Equiv.Perm (Fin t) // ∀ j, P.block (σ j) = P.block j} → (J.model hc).Lift
  op : ∀ σ, ParabolicModel.Operator J.levi.representation (w σ)
  regular : ∀ σ, ArthurAction.{u,r,max u r} (GeneralLinear J.rank E.E) (op σ).selfMap.toLinearMap
  j : GeneralLinear J.rank E.E →* T.G
  e : ∀ (c : S.packet.Occ) σ, letI := A.loc
    letI := A.nonarch
    S.model (S.packet.label c) ⊗[ℂ] (regular σ).V ≃ₗ[ℂ] (A.act (S.packet.label c) (P.perm σ)).V
  geometry : ∀ c σ, letI := A.loc
    letI := A.nonarch
    (A.act (S.packet.label c) (P.perm σ)).SubgroupData (regular σ) j (e c σ)

end Presentation

namespace PacketCoordinates
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {A : PacketCoordinates B} {R : D.Operators} {G : Index (Quadratic W)}
    {Y : A.Charts R G}

/-- The subgroup and row comparisons for the regular operator models on the
selected splittings. -/
def ChosenRegularMerge (C : Selection Y) (Z : ChartLines.{u,v,w,i,g,r,o,a,d,f,l} R G) : Prop :=
  ∀ {L M : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {t : ℕ} {x : Key K}
    (p : B.Presentation x) (P : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M (t+2))
    (X : P.ArthurModels), ChosenModel C Z x p P X →
    ∃ (J : P.Merged)
      (hc : IsClosed (J.shape.parabolic A.blocks.E : Set (GeneralLinear J.rank A.blocks.E)))
      (_ : LocallyCompactSpace (GeneralLinear J.rank A.blocks.E))
      (_ : NonarchimedeanGroup (GeneralLinear J.rank A.blocks.E))
      (H : Presentation.ArthurMerge X J hc),
      ∀ σ, RowModel.{u,z,u,r} (H.op σ) J.shape (outsideFirst J σ.val)
end PacketCoordinates
open PacketCoordinates

/-- On the selected models, regular subgroup comparisons and the GL row
identities suffice for the normalized permutation comparisons. -/
def ArthurPermutationsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {A : PacketCoordinates B} {R : D.Operators} {G : Index (Quadratic W)}
    {Y : A.Charts R G} (C : Selection Y) (Z : ChartLines.{u,v,w,i,g,r,o,a,d,f,l} R G),
    ChosenRegularMerge.{u,v,w,i,g,r,o,a,z,d,f,l} C Z → ChosenPermutations C

end Langlands.Endoscopy.CoTempered
