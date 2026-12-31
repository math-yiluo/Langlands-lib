import Langlands.Endoscopy.CoTempered.ArthurChartCuts
import Langlands.Endoscopy.CoTempered.ComponentSwapAssembly
import Langlands.Endoscopy.CoTempered.StarComponentInputs
import Langlands.Endoscopy.CoTempered.StarDistinguishedReduction

/-! # The scalar relation via regular Arthur models and distinguished actions -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind UntwistedGL PacketCoordinates
open GenericIntertwining PacketTable.Transfers Tempered
open scoped Classical
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency.types false
section
universe u v w i g r o a z
namespace PacketCoordinates

/-- The merged general linear model and the untwisted row test on each selected induction. -/
def ChosenMerge {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {A : PacketCoordinates B} {R : D.Operators} {G : Index (Quadratic W)}
    {Y : A.Charts R G} (C : Selection Y) : Prop :=
  ∀ {L M : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {t : ℕ} {x : Key K}
    (p : B.Presentation x) (P : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M (t+2)),
    Chosen C x p P →
    ∃ (J : P.Merged)
      (hc : IsClosed (J.shape.parabolic A.blocks.E : Set (GeneralLinear J.rank A.blocks.E)))
      (_ : LocallyCompactSpace M.G) (_ : NonarchimedeanGroup M.G)
      (_ : SecondCountableTopology M.G)
      (_ : LocallyCompactSpace L.G) (_ : NonarchimedeanGroup L.G)
      (_ : LocallyCompactSpace (GeneralLinear J.rank A.blocks.E))
      (_ : NonarchimedeanGroup (GeneralLinear J.rank A.blocks.E))
      (X : P.PermutationRealization J hc),
      ∀ σ, RowModel.{u,z,u,r} (X.op σ) J.shape (outsideFirst J σ.val)

end PacketCoordinates
end

universe u t v k i g r o a s z b d f l

/-- The assigned Aubert rows and regular chart comparisons give the inputs
for the distinguished action, which in turn yields the scalar relation. -/
def ArthurScalarStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    (G : Index (Quadratic V)), L.PacketInput G → L.ComponentTemperedInput G →
    StarTablePairings L G →
    (∀ ψ, G.CoTempered ψ → (L.transfer G.extension).ECR2 (G.key ψ)) →
    ∀ U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree,
    U.Assigned → ∀ (A : PacketCoordinates (L.table G.extension))
      {P : StarPlace.{u,t} V} (M : StarFieldModels P (L.table G.extension)),
    StandardRange (L.table G.extension) → SwapAnalysis.{u,t,v,k,i,g,r,o,a,s,z} L G U M →
    (∀ (x : Key G.extension), InRange G x → ∀ p : (L.table G.extension).Presentation x,
      ∀ j, Generic.ProductECR (L.table G.extension) ((L.table G.extension).packet p.residual)
        ((L.transfer G.extension).E p.residual j)) →
    ∀ {Y : A.Charts (L.ops G.extension) G} (C : Selection Y)
      (Z : ChartLines.{t,v,k,i,g,max g r,o,a,d,f,l} (L.ops G.extension) G),
    ChosenMerge.{t,v,k,i,g,max g r,o,a,b} C → ChosenGeometry C Z →
    StarComponentInputs L G U ∧
      ((∀ x : Key G.extension, InRange G x → StarDistinguishedAt L x) →
        ∀ ψ, G.CoTempered ψ → (L.ops G.extension).Scalar (G.key ψ))

end Langlands.Endoscopy.CoTempered
