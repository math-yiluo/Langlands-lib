import Langlands.Endoscopy.CoTempered.StarCatalogKey
import Langlands.Endoscopy.CoTempered.StarBlockChange
import Langlands.Endoscopy.CoTempered.StarInitialRows

/-! # Realizing the simultaneous shortening in a packet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil
open scoped Classical
universe t v k i g r o s w u

/-- Realize the lowered parameter in the family of the original tempered key,
using the labels read from the characters in the fixed Weil coordinates. -/
def StarLowerBlocksStatement : Prop :=
  StarBlockChangeStatement.{t,v,k,i,g,r,o,s} → StarCatalogKeyStatement.{t,v,k,i,g,r,o,s} →
  StarBlockAssemblyStatement.{t} → DirectSumLStatement.{t} → ParityMatrixStatement.{t} →
  IndexParameterStatement.{t} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {Y : Type s} [Group Y] [TopologicalSpace Y]
    {π : ∀ b, ARep nonarchimedean Y (B.C.dim b)} (_M : B.TensorCatalog π)
    (_A : PacketCoordinates B), B.OrdinaryDeterminants → (∀ x, B.Presents x) →
  ∀ {W : Type w} [DecidableEq W] {F : StarFactors.{u}}
    {base : V ≃ₜ* Langlands.Weil.Local.localWeilGroup F.F}
    (basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)) (L : TableLabels B W),
    (∀ x : Key K, Nonempty (StarCoordinates F x.G base)) →
    (∀ x : Key K, x.G.Tempered x.ψ → ∀ e : StarCoordinates F x.G base,
      Nonempty (TemperedBlockLabels L basis x e)) →
  ∀ σ : TableOcc B, ∀ ρ d, 2 ≤ d → (ρ,d) ∈ σ.param L →
    ∃ y : Key K, y.G.Tempered y.ψ ∧ (B.P y).bad = 0 ∧ σ.key.G.SameFamily y.G ∧
      Finset.univ.val.map (L.label y) = lowerBlocks ρ d (σ.param L)

end Langlands.Endoscopy.CoTempered
