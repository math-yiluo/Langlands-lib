import Langlands.Endoscopy.CoTempered.GoodPartValues
import Langlands.Endoscopy.CoTempered.PacketStage
import Langlands.Endoscopy.Classification.LocalBlockTwist

/-! # Traces in the common Arthur block catalog -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind

universe t v k i g r o s

/-- The common Weil coordinates identify exactly the elements with the same
image in the ground Weil group. -/
def GroundCompatible {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type s} [Group W] [TopologicalSpace W]
    {ρ : ∀ b, ARep nonarchimedean W (B.C.dim b)} (M : B.BlockModels ρ) : Prop :=
  ∀ (x y : Key K) (w : x.G.Weil) (w' : y.G.Weil),
    ground x.G w = ground y.G w' ↔ M.weil x.G x.field_eq w = M.weil y.G y.field_eq w'

/-- Distinct simple blocks at the base key give both recognition by traces
across keys and linear independence on every single key. -/
def StarCatalogStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} (_A : PacketCoordinates B)
    {W : Type s} [Group W] [TopologicalSpace W]
    {ρ : ∀ b, ARep nonarchimedean W (B.C.dim b)} (M : B.BlockModels ρ),
    GroundCompatible M → BlockTraceCatalog B ∧
      ∀ x : Key K, LinearIndependent ℂ (fun b : B.C.Block => fun z =>
        Matrix.trace ((B.block x.G x.field_eq b).val z).val)

end Langlands.Endoscopy.CoTempered
